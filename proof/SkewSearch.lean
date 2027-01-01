-- A concrete search from initial points. The only inputs to solvePoints
-- are the seed and the observation budget. Expected properties of the
-- result are tested after the solver has returned its first verified fit.
import Tilted
import Discover
set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace SkewSearch
open Region Space SuperCA

def slanted : Program → Bool
  | .layers z =>
    z.cuts.any fun c => c.path.any fun p => p.contact && Layer.slope p != 0
  | _ => false

def report : Option Program → Bool
  | none => false
  | some w => start w == 1624 && period w == 180 && slanted w

theorem found : report (Discover.solvePoints (Tilted.seed true 500) 1984) = true := by
  native_decide

theorem from_report {xs : List P} {n : Nat} (h : report (Discover.solvePoints xs n) = true) :
    ∃ w : Program, Discover.solvePoints xs n = some w ∧
      start w = 1624 ∧ period w = 180 ∧ slanted w = true ∧ Sound xs w ∧
      Growth.Quadratic (live xs) := by
  cases e : Discover.solvePoints xs n with
  | none => simp only [e,report,Bool.false_eq_true] at h
  | some w =>
    simp only [e,report,Bool.and_eq_true,beq_iff_eq] at h
    have ok := Discover.points_sound e
    exact ⟨w,rfl,h.1.1,h.1.2,h.2,ok,Growth.certified ok.accepted⟩

theorem learned :
    ∃ w : Program, Discover.solvePoints Tilted.good 1984 = some w ∧
      start w = 1624 ∧ period w = 180 ∧ slanted w = true ∧ Sound Tilted.good w ∧
      Growth.Quadratic (live Tilted.good) := from_report found

#print axioms SkewSearch.from_report
#print axioms SkewSearch.learned
end SkewSearch
