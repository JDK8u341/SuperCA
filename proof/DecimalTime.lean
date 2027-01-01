-- Closed forms used by the long decimal regression. The exponent and
-- the number of four-step increments are independent natural numbers.
import Beyond
set_option autoImplicit false
set_option maxHeartbeats 1400000
namespace Beyond.Counts
open Region Space

theorem decimalTime (k m : Nat) :
    Population (run (live DenseA.initial) (10^(k+2)+4*m))
      (25*10^(2*k+2)+(85+20*m)*10^(k+1)+(4*m*m+34*m+197)) := by
  have hp : 0 < 10^k := Nat.pow_pos (by decide)
  have enough : 14 ≤ 25*10^k+m := by omega
  have h := allMultiples (25*10^k+m) enough
  have clock : 4*(25*10^k+m) = 10^(k+2)+4*m := by rw [Nat.pow_add]; grind
  have total : 4*(25*10^k+m)*(25*10^k+m)+34*(25*10^k+m)+197 =
      25*10^(2*k+2)+(85+20*m)*10^(k+1)+(4*m*m+34*m+197) := by
    rw [Nat.two_mul,Nat.pow_add 10 (k+k) 2,Nat.pow_add 10 k k,Nat.pow_add 10 k 1]
    grind
  rwa [total,clock] at h

-- For any decimal power 10^n with n >= 5, both requested counts start
-- with 25, end with 197 or 235, and have exactly 2n decimal places.
theorem significant (k m : Nat) (hm : m ≤ 1) {pop : Nat}
    (ok : Population (run (live DenseA.initial) (10^(k+5)+4*m)) pop) :
    pop / 10^(2*(k+5)-2) = 25 ∧ pop % 1000 = 197+38*m ∧
    10^(2*(k+5)-1) ≤ pop ∧ pop < 10^(2*(k+5)) := by
  have h := decimalTime (k+3) m
  rw [show k+3+2=k+5 by omega] at h
  have eq := population_unique ok h
  rw [show 2*(k+3)+2=k+k+8 by omega,show k+3+1=k+4 by omega,
      Nat.pow_add 10 (k+k) 8,Nat.pow_add 10 k k,Nat.pow_add 10 k 4] at eq
  rw [show 2*(k+5)-2=k+k+8 by omega,show 2*(k+5)-1=k+k+9 by omega,
      show 2*(k+5)=k+k+10 by omega,Nat.pow_add 10 (k+k) 8,
      Nat.pow_add 10 (k+k) 9,Nat.pow_add 10 (k+k) 10,Nat.pow_add 10 k k]
  have positive : 0 < 10^k := Nat.pow_pos (by decide)
  have big := Nat.le_mul_of_pos_right (10^k) positive
  have e : m = 0 ∨ m = 1 := by omega
  have div (x d : Nat) (hd : 0 < d) (l : 25*d ≤ x) (u : x < 26*d) : x / d = 25 := by
    have left := (Nat.le_div_iff_mul_le hd).mpr l
    have right := (Nat.div_lt_iff_lt_mul hd).mpr u
    omega
  rcases e with rfl|rfl <;>
    simp only [Nat.reducePow,Nat.reduceMul,Nat.reduceAdd] at eq ⊢ <;>
    refine ⟨div _ _ ?_ ?_ ?_,?_,?_,?_⟩ <;> omega

#print axioms Beyond.Counts.decimalTime
#print axioms Beyond.Counts.significant
end Beyond.Counts
