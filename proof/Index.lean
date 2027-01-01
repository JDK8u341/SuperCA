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

def prepare (xs : List P) (w : Program) : Cache :=
  let past := freeze (simulate xs 0) (start w) entry
  let data := match w with
    | .chart c => chartRows c xs
    | .band c => bandRows c xs
    | .family c => familyRows c xs
    | .mosaic z => mosaicRows (Mosaic.root xs z) z.body
    | .layers z => layerRows z.body (Layer.root xs z) z.cuts
  ⟨past,start w,period w,data⟩

def Cache.frame (d : Cache) (t : Nat) : Frame :=
  if t < d.base then get d.past t else
    let (draw,weight) := d.phases ((t-d.base)%d.cycle)
    let n := (t-d.base)/d.cycle
    (draw n,weight.eval n)

theorem earlier (xs : List P) (w : Program) (t : Nat) (ht : t < start w) :
    (prepare xs w).frame t = (board xs t w,population xs t w) := by
  simp only [Cache.frame,prepare,ite_eq_left ht,stored _ 0 _ t ht,Nat.zero_add,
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
  simp only [Cache.frame,prepare]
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
    simp only [eq,cnt,board,population,Layer.query,Layer.count,Layer.weight,ite_eq_right ht]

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
  (Discover.auto s horizon).map (prepare (cells s))

theorem replay_sound {s cert : String} {d : Cache} (h : compileFile s cert = some d) :
    Correct (cells s) d := by
  unfold compileFile at h
  split at h
  · next accepted => cases h; exact correct (file_sound accepted)
  · contradiction

theorem discover_sound {s : String} {horizon : Nat} {d : Cache}
    (h : discover s horizon = some d) : Correct (cells s) d := by
  obtain ⟨_,v,rfl⟩ := Option.map_eq_some_iff.mp h
  exact correct (Discover.auto_sound v)

#print axioms SuperCA.Index.correct
#print axioms SuperCA.Index.discover_sound
#print axioms SuperCA.Index.replay_sound
end SuperCA.Index
