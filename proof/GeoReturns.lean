-- Return times, including clocks whose first translation is negative.
-- State the affine law over Nat with both nonnegative offsets on the left.
import GeoDifference
set_option autoImplicit false
set_option maxHeartbeats 2400000
namespace SuperCA.Geometric
open Region Space

def Model.epoch (m : Model) (j : Nat) := m.instant (roundNo m.gain j)

theorem Model.affine (m : Model) (j : Nat) :
    m.epoch (j+1) + m.gain*m.start = (m.gain+1)*m.epoch j + m.stride := by
  rw [epoch,epoch,roundNo,instant,instant,advance]
  grind

theorem Model.recurrence {m : Model} {xs : Pic} (ok : Sound xs m)
    {A B N : Nat} (factor : m.gain+1 = A) (bias : m.stride = m.gain*m.start+B)
    (population : profile m.route 0 = N) (j : Nat) :
    m.epoch (j+1) = A*m.epoch j+B ∧ Population (run (live xs) (m.epoch j)) N := by
  constructor
  · have h := m.affine j
    rw [factor,bias] at h
    omega
  · rw [← population]
    exact (Model.valid ok.accepted).fresh j 0 (Nat.zero_le _)

theorem Model.exponential {m : Model} {xs : Pic} (ok : Sound xs m) (j : Nat) :
    2^j ≤ m.epoch j + 1 := by
  have v := Model.valid ok.accepted
  have := Nat.le_mul_of_pos_right (roundNo m.gain j) v.positive
  have := doubling v.gain j
  unfold epoch instant
  omega

theorem Sound.noDifferences {m : Model} {xs : Pic} (ok : Sound xs m)
    (T k d p : Nat) (hd : 0 < d) (hp : 0 < p) :
    ¬ ∀ s, T ≤ s → difference d (fun t => population xs t m) k (s+p) =
      difference d (fun t => population xs t m) k s :=
  (peaks ok).ambiguous.notPeriodic _ ok.size T k d p hd hp

#print axioms SuperCA.Geometric.Model.recurrence
#print axioms SuperCA.Geometric.Model.exponential
#print axioms SuperCA.Geometric.Sound.noDifferences
end SuperCA.Geometric
