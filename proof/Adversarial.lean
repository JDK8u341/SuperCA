import Dense
set_option autoImplicit false
set_option maxHeartbeats 1200000
open Region Space
namespace Delayed

-- Four extra cells in a corner. The modified certificate predicts four
-- more live cells in every phase. The prediction survives many samples.
def source := include_str "../examples/late-block.txt"
def seed := cells source
def fake : Spec :=
  { DenseA.model with
    weights := DenseA.model.weights.map (fun a => { a with base := a.base+4 }) }

theorem rejected : verify seed fake = false := by native_decide

def fitsUntil (start : Nat) (xs : List P) : Nat → Bool
  | 0 => true
  | n+1 =>
    (xs.length == count seed fake start) && fitsUntil (start+1) (sparseStep xs) n

theorem matchesBefore (t n : Nat)
    (h : fitsUntil t (simulate seed t) n = true)
    (j : Nat) (lo : t ≤ j) (hi : j < t+n) :
    Population (run (live seed) j) (count seed fake j) := by
  induction n generalizing t with
  | zero => omega
  | succ n ih =>
    rw [fitsUntil,Bool.and_eq_true,beq_iff_eq] at h
    by_cases eq : j = t
    · subst j
      rw [← simCorrect]
      exact ⟨_,simND _ _,h.1,live_spec _⟩
    · exact ih (t+1) h.2 (by omega) (by omega)

theorem pass48 : fitsUntil 56 (simulate seed 56) 48 = true := by native_decide

theorem fooled (t : Nat) (lo : 56 ≤ t) (hi : t < 104) :
    Population (run (live seed) t) (count seed fake t) :=
  matchesBefore 56 48 pass48 t lo hi

theorem collision : Population (run (live seed) 104) 3790 := by
  rw [← simCorrect]
  exact ⟨_,simND _ _,by native_decide,live_spec _⟩

theorem failure : ¬ Population (run (live seed) 104) (count seed fake 104) := by
  have forecast : count seed fake 104 = 3789 := by native_decide
  rw [forecast]
  intro h
  have := population_unique collision h
  omega

theorem newCell : run (live seed) 104 2 1 = true ∧
    run (live DenseA.initial) 104 2 1 = false := by
  rw [← simCorrect,← simCorrect]
  native_decide

-- A separate direct contradiction, with no call to the decision procedure
-- for verification. The generic soundness theorem rules out acceptance.
theorem rejectedBySoundness : verify seed fake ≠ true := by
  intro ok
  exact failure (verify_population ok 104)

#print axioms Delayed.fooled
#print axioms Delayed.rejectedBySoundness
end Delayed
