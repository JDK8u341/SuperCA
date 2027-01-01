import Prepared
set_option autoImplicit false
set_option maxHeartbeats 1800000
namespace SuperCA.Index
open Region Space

structure Cache where
  past : Array Frame
  base : Nat
  cycle : Nat
  phases : Phases

def assemble (xs : List P) (w : Program) (past : Array Frame)
    (atTime : Nat → List P) : Cache :=
  let data := match w with
    | .chart c => chartRows c (atTime c.start)
    | .band c => bandRows c (atTime c.start)
    | .family c => familyRows c (atTime c.start)
    | .mosaic z => mosaicRows (Mosaic.root xs z) z.body
    | .layers z => layerRows z.body (atTime z.w.start) z.cuts
  ⟨past,start w,period w,data⟩

def prepare (xs : List P) (w : Program) : Cache :=
  assemble xs w (freeze (simulate xs 0) (start w) entry) (simulate xs)

-- Reuse the observed prefix, including the starting state of the first
-- phase. A horizon shorter than the proposed start is still handled.
def historyFrames (xs : List P) (h : Discover.Snapshots) (k : Nat) : Array Frame :=
  if k ≤ h.size then ((h.toList.take k).map entry).toArray
  else freeze (simulate xs 0) k entry

theorem historyFrames_eq (xs : List P) (n k : Nat) :
    historyFrames xs (Discover.observe xs n) k = freeze (simulate xs 0) k entry := by
  simp only [historyFrames,Discover.observe,List.size_toArray,Discover.length,
    List.toList_toArray]
  split
  · next hk => rw [Discover.history_take _ _ _ hk]; rfl
  · rfl

def reuse (xs : List P) (h : Discover.Snapshots) (w : Program) : Cache :=
  assemble xs w (historyFrames xs h (start w)) (Discover.lookup xs h)

theorem reuse_eq (xs : List P) (n : Nat) :
    reuse xs (Discover.observe xs n) = prepare xs := by
  funext w
  rw [reuse,historyFrames_eq,Discover.lookup_eq]
  rfl

def Cache.frame (d : Cache) (t : Nat) : Frame :=
  if t < d.base then get d.past t else
    let (draw,weight) := d.phases ((t-d.base)%d.cycle)
    let n := (t-d.base)/d.cycle
    (draw n,weight.eval n)

theorem earlier (xs : List P) (w : Program) (t : Nat) (ht : t < start w) :
    (prepare xs w).frame t = (board xs t w,population xs t w) := by
  simp only [Cache.frame,prepare,assemble,ite_eq_left ht,stored _ 0 _ t ht,Nat.zero_add,
    entry,compact_correct]
  cases w with
  | chart c =>
    change t < c.start at ht
    simp only [board,population,query,count,ite_eq_left ht]
  | band c =>
    change t < c.start at ht
    simp only [board,population,Band.query,Band.count,ite_eq_left ht,simCorrect]
  | family c =>
    change t < c.start at ht
    simp only [board,population,Family.query,Family.count,ite_eq_left ht,simCorrect]
  | mosaic z =>
    change t < z.start at ht
    simp only [board,population,Mosaic.query,Mosaic.count,ite_eq_left ht]
  | layers z =>
    change t < z.w.start at ht
    simp only [board,population,Layer.query,Layer.count,ite_eq_left ht]

theorem later (xs : List P) (w : Program) (hp : 0 < period w) (h : check xs w = true) (t : Nat)
    (ht : ¬t < start w) :
    (prepare xs w).frame t = (board xs t w,population xs t w) := by
  simp only [Cache.frame,prepare,assemble]
  have hr := Nat.mod_lt (t-start w) hp
  cases w with
  | chart c =>
    simp only [start,period] at ht hr ⊢
    obtain ⟨eq,cnt⟩ := chart_row c xs _ ((t-c.start)/c.period) hr
    simp only [eq,cnt,board,population,Region.query,count,ite_eq_right ht]
    apply Prod.ext
    · funext x y; rfl
    · rfl
  | band c =>
    simp only [start,period] at ht hr ⊢
    obtain ⟨eq,cnt⟩ := band_row c xs _ ((t-c.start)/c.period) hr
    simp only [eq,cnt,board,population,Band.query,Band.count,ite_eq_right ht]
    apply Prod.ext
    · funext x y; rfl
    · rfl
  | family c =>
    simp only [start,period] at ht hr ⊢
    obtain ⟨eq,cnt⟩ := family_row c xs _ ((t-c.start)/c.period) hr
    simp only [eq,cnt,board,population,Family.query,Family.count,ite_eq_right ht]
    rfl
  | mosaic z =>
    simp only [start,period] at ht hr ⊢
    change Mosaic.test z.period [] (Mosaic.root xs z) z.body = true at h
    obtain ⟨eq,cnt⟩ := mosaic_row h _ ((t-z.start)/z.period) hr
    simp only [eq,cnt,board,population,Mosaic.query,Mosaic.count,Mosaic.weight,ite_eq_right ht]
  | layers z =>
    simp only [start,period] at ht hr ⊢
    obtain ⟨eq,cnt⟩ := layer_row z.body (Layer.root xs z) z.cuts rfl _
      ((t-z.w.start)/z.body.period) hr
    simp only [Layer.root] at eq cnt
    simp only [eq,cnt,board,population,Layer.query,Layer.count,Layer.weight,Layer.root,ite_eq_right ht]

def Correct (xs : List P) (cache : Cache) :=
  ∀ t : Nat, run (live xs) t = (cache.frame t).1 ∧
    Population (run (live xs) t) (cache.frame t).2

theorem correct {xs : List P} {w : Program} (h : Sound xs w) :
    Correct xs (prepare xs w) := by
  intro t
  have e : (prepare xs w).frame t = (board xs t w,population xs t w) := by
    by_cases ht : t < start w
    · exact earlier xs w t ht
    · exact later xs w h.pos h.accepted t ht
  rw [e]
  exact ⟨h.full t,h.size t⟩

def compileFile (s cert : String) : Option Cache :=
  if verifyFile s cert then some (prepare (cells s) ((parse cert).getD default)) else none

def discover (s : String) (horizon : Nat) : Option Cache :=
  if rectangle s then
    let xs := cells s
    let observed := Discover.observe xs horizon
    (Discover.solveFrom xs horizon observed).map (reuse xs observed)
  else none

theorem discover_eq (s : String) (horizon : Nat) :
    discover s horizon = (Discover.auto s horizon).map (prepare (cells s)) := by
  simp only [discover,Discover.auto,Discover.solvePoints,reuse_eq]
  split <;> rfl

theorem replay_sound {s cert : String} {d : Cache} (h : compileFile s cert = some d) :
    Correct (cells s) d := by
  unfold compileFile at h
  split at h
  · next accepted => cases h; exact correct (file_sound accepted)
  · contradiction

theorem discover_sound {s : String} {horizon : Nat} {d : Cache}
    (h : discover s horizon = some d) : Correct (cells s) d := by
  rw [discover_eq] at h
  obtain ⟨_,v,rfl⟩ := Option.map_eq_some_iff.mp h
  exact correct (Discover.auto_sound v)

#print axioms SuperCA.Index.reuse_eq
#print axioms SuperCA.Index.discover_eq
#print axioms SuperCA.Index.correct
#print axioms SuperCA.Index.discover_sound
#print axioms SuperCA.Index.replay_sound
end SuperCA.Index
