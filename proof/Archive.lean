import Index
set_option autoImplicit false
set_option maxHeartbeats 1600000
namespace SuperCA.Archive
open Region Space Index

structure Pages where
  stride : Nat
  saved : Array (List P)

def keep (step : Nat) (xs : List P) : Nat → List (List P)
  | 0 => []
  | left+1 => xs :: keep step (march xs step) left

def build (xs : List P) (stride horizon : Nat) : Pages :=
  ⟨stride,(keep stride (simulate xs 0) (horizon/stride+1)).toArray⟩

def Valid (xs : List P) (d : Pages) (horizon : Nat) :=
  0 < d.stride ∧ ∀ i : Nat, i*d.stride ≤ horizon →
  d.saved[i]? = some (simulate xs (i*d.stride))

def Pages.restore (d : Pages) (t : Nat) :=
  march (get d.saved (t/d.stride)) (t%d.stride)

theorem keep_at (xs : List P) (step k left i : Nat) (hi : i < left) :
    (keep step (simulate xs k) left)[i]? = some (simulate xs (k+i*step)) := by
  induction left generalizing k i with
  | zero => omega
  | succ left ih =>
    cases i with
    | zero => simp [keep]
    | succ i =>
      rw [keep,List.getElem?_cons_succ,march_eq,ih (k+step) _ (by omega),
        Nat.succ_mul,show k+step+i*step = k+(i*step+step) by omega]

theorem build_valid (xs : List P) (stride horizon : Nat) (hs : 0 < stride) :
    Valid xs (build xs stride horizon) horizon := by
  refine ⟨hs,?_⟩
  intro i h
  change i*stride ≤ horizon at h
  have e : i < horizon/stride+1 := Nat.lt_succ_of_le ((Nat.le_div_iff_mul_le hs).mpr h)
  simp only [build,List.getElem?_toArray,keep_at _ _ _ _ i e,Nat.zero_add]

theorem restored {d : Pages} {xs : List P} {horizon : Nat} (v : Valid xs d horizon)
    (t : Nat) (ht : t ≤ horizon) : d.restore t = simulate xs t := by
  have hi := Nat.le_trans (Nat.div_mul_le_self t d.stride) ht
  simp only [Pages.restore,Index.get,v.2 _ hi,Option.getD_some,march_eq]
  rw [Nat.mul_comm,Nat.div_add_mod]

-- Taking pages numbered 0,2,4,... while doubling the stride preserves all
-- recoverable observations. The guarantee includes the last partial page.
def compact (d : Pages) (horizon : Nat) : Pages :=
  let count := horizon/(2*d.stride)+1
  ⟨2*d.stride,((List.range count).map (fun j => get d.saved (j*2))).toArray⟩

theorem compact_valid {d : Pages} {xs : List P} {horizon : Nat} (v : Valid xs d horizon) :
    Valid xs (compact d horizon) horizon := by
  have hs : 0 < 2*d.stride := by have := v.1; omega
  refine ⟨hs,?_⟩
  intro i hi
  change i*(2*d.stride) ≤ horizon at hi
  have hr := Nat.lt_succ_of_le ((Nat.le_div_iff_mul_le hs).mpr hi)
  rw [← Nat.mul_assoc] at hi
  simp only [compact,List.getElem?_toArray,List.getElem?_map,
    List.getElem?_range hr,Option.map_some,Index.get,v.2 _ hi,Option.getD_some,Nat.mul_assoc]

-- Long periods use the sparse page path. For a time after the checkpoint,
-- restore a phase *in the first cycle* and fold the queried coordinate.
def pageFrame (d : Pages) (w : Band.Spec) (t : Nat) : Frame :=
  if t < w.start then entry (d.restore t) else
    let r := (t-w.start)%w.period
    let n := (t-w.start)/w.period
    (bandPainter w.model (d.restore (w.start+r)) n,(w.coef r).eval n)

theorem page_correct {xs : List P} {d : Pages} {w : Band.Spec}
    (v : Valid xs d (w.start+w.period)) (ok : Band.Checked (live xs) w) (t : Nat) :
    run (live xs) t = (pageFrame d w t).1 ∧
    Population (run (live xs) t) (pageFrame d w t).2 := by
  have hp : 0 < w.period := by
    obtain ⟨_,_,h⟩ := ok
    exact (Band.tailFacts h).pos
  have p := Band.allPopulations (seed := xs) ok t
  have eq : pageFrame d w t = (Band.query (live xs) w t,Band.count xs w t) := by
    rw [pageFrame,Band.query,Band.count]
    split
    · next early =>
      simp only [restored v t (by omega),entry,compact_correct,simCorrect]
    · have hr := Nat.mod_lt (t-w.start) hp
      dsimp only
      rw [restored v (w.start+(t-w.start)%w.period) (by omega)]
      simp only [bandPainter,compact_correct,simCorrect,run_add]
      rfl
  rw [eq]
  exact ⟨Band.allBoards ok t,p⟩

def familyFrame (d : Pages) (w : Extension.Spec) (t : Nat) : Frame :=
  if t < w.start then entry (d.restore t) else
    let r := (t-w.start)%w.period
    let n := (t-w.start)/w.period
    (familyPainter w.model (d.restore (w.start+r)) n,(w.coef r).eval n)

theorem family_correct {xs : List P} {d : Pages} {w : Extension.Spec}
    (v : Valid xs d (w.start+w.period)) (ok : Family.Checked (live xs) w) (t : Nat) :
    run (live xs) t = (familyFrame d w t).1 ∧
    Population (run (live xs) t) (familyFrame d w t).2 := by
  have hp : 0 < w.period := by
    obtain ⟨_,_,h⟩ := ok
    exact (Family.tailFacts h).pos
  have p := Family.allPopulations (seed := xs) ok t
  have eq : familyFrame d w t = (Family.query (live xs) w t,Family.count xs w t) := by
    rw [familyFrame,Family.query,Family.count]
    split
    · next early =>
      simp only [restored v t (by omega),entry,compact_correct,simCorrect]
    · have hr := Nat.mod_lt (t-w.start) hp
      dsimp only
      rw [restored v (w.start+(t-w.start)%w.period) (by omega)]
      simp only [familyPainter,compact_correct,simCorrect,run_add]
      rfl
  rw [eq]
  exact ⟨Family.allBoards ok t,p⟩

-- The per-request number of Life steps is strictly below stride, even
-- when t is an arbitrary natural much larger than any machine integer.
def chosen (w : Band.Spec) (t : Nat) :=
  if t < w.start then t else w.start+(t-w.start)%w.period

theorem family_bound {w : Extension.Spec} (hp : 0 < w.period) {s : Nat} (hs : 0 < s) (t : Nat) :
    let u := if t < w.start then t else w.start+(t-w.start)%w.period
    u < w.start+w.period ∧ u % s < s := by
  dsimp only
  refine ⟨?_,Nat.mod_lt _ hs⟩
  have := Nat.mod_lt (t-w.start) hp
  split <;> omega

theorem step_bound {w : Band.Spec} (hp : 0 < w.period) {s : Nat} (hs : 0 < s) (t : Nat) :
    chosen w t < w.start+w.period ∧ chosen w t % s < s := by
  refine ⟨?_,Nat.mod_lt _ hs⟩
  have := Nat.mod_lt (t-w.start) hp
  unfold chosen
  split <;> omega

#print axioms SuperCA.Archive.compact_valid
#print axioms SuperCA.Archive.page_correct
#print axioms SuperCA.Archive.step_bound
#print axioms SuperCA.Archive.family_correct
end SuperCA.Archive
