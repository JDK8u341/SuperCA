-- Check the supplied checkpoint, period, population and centre bit
-- against the actual rectangle. The seed in the outer CSV is an ID.
import FleetFile
import Dimensions
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace SuperCA.Survey
open Region Space Fleet

def verify (xs : List P) (w : Model) (t m : Nat) (q : P) (bit : Nat) : Bool :=
  let gs := groups xs w
  if w.start ≤ t && 0 < w.period && test w.period gs then
    let dt := t-w.start
    let as := phase (dt%w.period) gs
    mass as == m && (picture (dt/w.period) as q.x q.y).toNat == bit
  else false

theorem sound {xs : List P} {w : Model} {t m : Nat} {q : P} {bit : Nat}
    (ok : verify xs w t m q bit = true) :
    Fleet.Sound xs w ∧ Population (run (live xs) t) m ∧
    (run (live xs) t q.x q.y).toNat = bit := by
  unfold verify at ok
  dsimp only at ok
  split at ok
  · next good =>
    simp only [Bool.and_eq_true,decide_eq_true_eq] at good
    simp only [Bool.and_eq_true,beq_iff_eq] at ok
    have v : Fleet.Sound xs w := Fleet.check_sound (by
      simp only [Fleet.check,Bool.and_eq_true,decide_eq_true_eq]
      exact ⟨good.1.2,good.2⟩)
    have h := v.size t
    rw [Fleet.population,Fleet.frame,ite_eq_right (Nat.not_lt.mpr good.1.1)] at h
    refine ⟨v,?_,?_⟩
    · rw [← ok.1]; exact h
    · rw [v.full t,Fleet.board,Fleet.frame,ite_eq_right (Nat.not_lt.mpr good.1.1)]
      exact ok.2
  · contradiction

#print axioms SuperCA.Survey.sound
end SuperCA.Survey
