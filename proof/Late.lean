import LateRoot
import Bounded
set_option autoImplicit false
open Region Space SuperCA
namespace Delayed

-- Witness extracted from the five independently moving finite groups.
-- All phases, all separations, and the 6144-generation prefix are checked.
def groups : List Layer.Cut := [
  ⟨⟨1,1⟩,2526,⟨3,3⟩,none⟩,
  ⟨⟨1,-1⟩,2828,⟨3,-3⟩,none⟩,
  ⟨⟨-1,1⟩,687,⟨-3,3⟩,none⟩,
  ⟨⟨-1,-1⟩,709,⟨-3,-3⟩,none⟩]

theorem motion : FiniteMotion.test 12 late groups = true := by native_decide
theorem periods : (List.range 12).all (fun r => FiniteMotion.size r late groups == 3075) =
    true := by native_decide

theorem after (t : Nat) : run (live seed) (6144+t) =
    FiniteMotion.pose (t%12) (t/12) late groups ∧
    Population (run (live seed) (6144+t)) 3075 := by
  rw [run_add,toLate]
  have u := FiniteMotion.everyFrame (by decide) motion t
  have n := List.all_eq_true.mp periods (t%12) (List.mem_range.mpr (Nat.mod_lt _ (by decide)))
  rw [beq_iff_eq] at n
  rw [n] at u
  exact u

theorem constant (t : Nat) (ht : 6144 ≤ t) : Population (run (live seed) t) 3075 := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le ht
  exact (after n).2

theorem noQuadraticModel (w : Program) : check seed w ≠ true :=
  FiniteMotion.noQuadratic constant w

theorem atMax : Population (run (live seed) (2^64-1)) 3075 := constant _ (by decide)
#print axioms Delayed.after
#print axioms Delayed.noQuadraticModel
#print axioms Delayed.atMax
end Delayed
