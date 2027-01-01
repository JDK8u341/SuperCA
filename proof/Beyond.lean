-- Equality over the entire machine-time domain does not imply a theorem
-- over Nat. This construction has finite, but very large, initial extent.
import Overtake
import Dense
set_option autoImplicit false
set_option maxHeartbeats 1800000
namespace Beyond
open Region Region.Layer Space Overtake

def delay : Nat := 2^62-28
def sparse (k : Nat) :=
  (gs.map (fun p => add p (ahead k)) ++
    (ls false).map (fun p => add p (offset k))) ++ plain

theorem finite (k : Nat) : live (sparse k) = predict false k 0 := by
  rw [sparse,joined,joined,live_map,live_map]
  rfl

-- Starting one step later places the first wrong cell at exactly 2^64.
def initial := simulate (sparse delay) 1
def forecast (t : Nat) := predict false delay (t+1)
def witness : P := ⟨83+2*delay,56+delay⟩
theorem length : 113 + delay*4 = 2^64+1 := by decide +kernel

theorem trajectory (t : Nat) : run (live initial) t = actual false delay (t+1) := by
  rw [initial,simCorrect,finite,← run_add,Nat.add_comm]
  rfl

theorem allBefore (t : Nat) (small : t < 2^64) : run (live initial) t = forecast t := by
  rw [trajectory]
  exact correctUntil false delay (t+1) (.inr (by rw [length]; omega))

theorem everyUInt64 (t : UInt64) : run (live initial) t.toNat = forecast t.toNat :=
  allBefore _ t.toNat_lt

theorem next :
    run (live initial) (2^64) witness.x witness.y = true ∧
    forecast (2^64) witness.x witness.y = false := by
  rw [trajectory,forecast,← length]
  exact firstError delay

theorem firstWrong : ∀ t : Nat, t ≤ 2^64 →
    (run (live initial) t = forecast t ↔ t < 2^64) := by
  intro t bound
  refine ⟨fun eq => ?_,allBefore t⟩
  by_cases h : t = 2^64
  · subst t
    have e := next.1
    rw [eq,next.2] at e
    contradiction
  · omega

-- A genuine quadratic example valid beyond every word size. Arithmetic
-- after extracting the phase polynomial is checked by the kernel.
namespace Counts
theorem phase : DenseA.model.start = 56 ∧ DenseA.model.period = 4 ∧
    DenseA.model.coef 0 = ⟨1457,150,8⟩ := by native_decide

theorem allMultiples (m : Nat) (hm : 14 ≤ m) :
    Population (run (live DenseA.initial) (4*m)) (4*m*m+34*m+197) := by
  let n := m-14
  have eq : m = n+14 := by unfold n; omega
  have h := ((verify_quadratic (seed := DenseA.initial) (w := DenseA.model) (accepted DenseA.ok) 0 (by rw [phase.2.1]; decide)).2 n).1
  rw [phase.1,phase.2.1,phase.2.2,show 56+(0+n*4) = 4*m by omega] at h
  have val : (Poly.mk 1457 150 8).eval n = 4*m*m+34*m+197 := by
    rw [eq]
    simp only [Poly.eval]
    have e := twiceChoose n
    rw [show 4*(n+14)*(n+14)+34*(n+14)+197 = 4*(n*n)+146*n+1457 by grind]
    omega
  rwa [val] at h

theorem successor : Population (run (live DenseA.initial) (2^64))
    85070591730234616022640976484473241797 := by
  have h := allMultiples (2^62) (by decide +kernel)
  rw [show 4*(2^62)*(2^62)+34*(2^62)+197 = 85070591730234616022640976484473241797 by decide +kernel,
    show 4*(2^62:Nat) = 2^64 by decide +kernel] at h
  exact h

theorem googol : Population (run (live DenseA.initial) (10^100))
    (25*10^198+85*10^99+197) := by
  have h := allMultiples (25*10^98) (by decide +kernel)
  rw [show 4*(25*10^98)*(25*10^98)+34*(25*10^98)+197 = 25*10^198+85*10^99+197 by decide +kernel,
    show 4*(25*10^98:Nat) = 10^100 by decide +kernel] at h
  exact h

end Counts

#print axioms Beyond.everyUInt64
#print axioms Beyond.next
#print axioms Beyond.Counts.googol
end Beyond
