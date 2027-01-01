import TreePages
set_option autoImplicit false
set_option maxHeartbeats 1800000
namespace SuperCA.Paged
open Index BlockPages Region Space

-- Shared pages hold the original prefix. At a partition each subtree
-- starts its own local clock at zero and builds its own phase pages.
def rows (d : Pages) (s : Nat) : Program → Phases
  | .chart w =>
    let ws := w.weights.toArray
    ⟨fun r => ((chartPainter w.c (restore d (w.start+r))).value,get ws r)⟩
  | .layers w => layers s w.body (restore d w.w.start) w.cuts
  | .mosaic z => tree s (restore d z.start) z.body
  | .band w =>
    let ws := w.weights.toArray
    ⟨fun r => ((bandPainter w.model (restore d (w.start+r))).value,get ws r)⟩
  | .family w =>
    let ws := w.weights.toArray
    ⟨fun r => ((familyPainter w.model (restore d (w.start+r))).value,get ws r)⟩

def span (w : Program) : Nat :=
  match w with
  | .mosaic _ | .layers _ => start w
  | _ => start w + period w

theorem rows_correct (xs : List P) (w : Program) (ok : check xs w = true)
    {s : Nat} (hs : 0 < s) (r : Nat) (hr : r < period w) :
    rows (build xs s (span w)) s w r = (prepare xs w).phases r := by
  cases w with
  | chart w => exact chart_eq (xs := xs) rfl hs w r hr
  | layers w =>
    simp only [rows,span,start,prepare,assemble,restored _ _ _ _ hs (Nat.le_refl _)]
    apply layers_eq _ hs _ _ _ hr
    rw [Blocks.simCorrect,simCorrect]
  | mosaic w =>
    simp only [rows,span,start,prepare,assemble,restored _ _ _ _ hs (Nat.le_refl _)]
    exact tree_eq (cs := w.body) (xs := Mosaic.root xs w) (gs := []) ok hs r hr
  | band w =>
    change r < w.period at hr
    simp only [rows,span,start,period,prepare,assemble,Index.bandRows,stored _ _ _ r hr,
      restored _ s _ _ hs (show w.start+r ≤ w.start+w.period by omega),
      bandPainter,compact_correct,Blocks.simCorrect,simCorrect]
  | family w =>
    change r < w.period at hr
    simp only [rows,span,start,period,prepare,assemble,Index.familyRows,stored _ _ _ r hr,
      restored _ s _ _ hs (show w.start+r ≤ w.start+w.period by omega),
      familyPainter,compact_correct,Blocks.simCorrect,simCorrect]

@[noinline] def buildReader (saved : Pages) (data : Phases) (base p : Nat) :
    Ready (Nat → Frame) :=
  ⟨fun t =>
    if t < base then entry (restore saved t)
    else
      let (paint,weight) := data ((t-base)%p)
      let n := (t-base)/p
      (paint n,weight.eval n)⟩

@[noinline] def read (xs : List P) (s : Nat) (w : Program) : Ready (Nat → Frame) :=
  let saved := build xs s (span w)
  let data := rows saved s w
  let base := start w
  let p := period w
  buildReader saved data base p

theorem agrees {xs : List P} {w : Program} (ok : Sound xs w) {s : Nat} (hs : 0 < s)
    (t : Nat) : read xs s w t = (prepare xs w).frame t := by
  have len : start w ≤ span w := by cases w <;> simp [span]
  by_cases ht : t < start w
  · simp only [read,buildReader,Cache.frame,prepare,assemble,ite_eq_left ht,stored _ 0 _ t ht,Nat.zero_add]
    exact sameFrame (xs := xs) rfl hs _ _ (by omega)
  · have hr := Nat.mod_lt (t-start w) ok.pos
    have e := rows_correct xs w ok.accepted hs _ hr
    simp only [read,buildReader,ite_eq_right ht,e,Cache.frame]
    simp only [prepare,assemble,ht,↓reduceIte]

theorem correct {xs : List P} {w : Program} (ok : check xs w = true) {s : Nat} (hs : 0 < s)
    (t : Nat) : run (live xs) t = (read xs s w t).1 ∧
      Population (run (live xs) t) (read xs s w t).2 := by
  rw [agrees (check_sound ok) hs]
  exact Index.correct (check_sound ok) t

#print axioms SuperCA.Paged.correct
end SuperCA.Paged
