-- Binary lifting for geometric time. A stride represents any number
-- of complete rounds. Doubling a stride squares 1+gain*stride.
import GeoClock
set_option autoImplicit false
set_option maxHeartbeats 2100000
namespace SuperCA.Geometric

def pick (gain bound q : Nat) : Nat :=
  if advance gain q ≤ bound then pick gain bound (advance gain q) else q
termination_by bound-q
decreasing_by unfold advance at *; omega

def combine (g x y : Nat) := x+y+x*y*g

theorem combine_assoc (g x y z : Nat) :
    combine g (combine g x y) z = combine g x (combine g y z) := by
  unfold combine
  grind

theorem combine_small (g x y : Nat) : x ≤ combine g x y := by
  unfold combine
  omega

theorem once (g x : Nat) : combine g x 1 = advance g x := by
  simp [combine,advance,Nat.add_assoc]

def Stride (g a : Nat) : Prop :=
  ∀ x b : Nat, combine g x a ≤ b → pick g b x = pick g b (combine g x a)

theorem single (g : Nat) : Stride g 1 := by
  intro x b h
  rw [once] at *
  rw [pick,ite_eq_left h]

theorem joined {g a b : Nat} (ha : Stride g a) (hb : Stride g b) :
    Stride g (combine g a b) := by
  intro x m h
  rw [← combine_assoc] at *
  exact (ha _ _ (Nat.le_trans (combine_small ..) h)).trans (hb _ _ h)

def skip (g b k : Nat) : Nat :=
  if 0 < k ∧ k ≤ b then
    let x := skip g b (combine g k k)
    let y := combine g x k
    if y ≤ b then y else x
  else 0
termination_by b+1-k
decreasing_by unfold combine; omega

theorem skips {g b k : Nat} (pos : 0 < k) (h : Stride g k) :
    skip g b k ≤ b ∧ b < combine g (skip g b k) k ∧ Stride g (skip g b k) := by
  rw [skip]
  split
  · have up : 0 < combine g k k := Nat.lt_of_lt_of_le pos (combine_small ..)
    obtain ⟨lo,hi,inside⟩ := skips (b := b) up (joined h h)
    rw [← combine_assoc] at hi
    dsimp only
    split
    · next le => exact ⟨le,hi,joined inside h⟩
    · exact ⟨lo,by omega,inside⟩
  · exact ⟨Nat.zero_le _,by simp [combine]; omega,by intro x m _; simp [combine]⟩
termination_by b+1-k
decreasing_by unfold combine; omega

theorem skip_exact (g b : Nat) : skip g b 1 = pick g b 0 := by
  obtain ⟨lo,hi,good⟩ := skips (b := b) (by decide : 0 < 1) (single g)
  have eq := good 0 b (by simpa [combine] using lo)
  simp only [combine,Nat.zero_add,Nat.zero_mul,Nat.add_zero] at eq
  rw [once] at hi
  rw [eq,pick,ite_eq_right (Nat.not_le_of_lt hi)]

def jumpSize (g : Nat) : Nat → Nat
  | 0 => 1
  | j+1 => combine g (jumpSize g j) (jumpSize g j)

theorem doubled (g j : Nat) : 1+g*jumpSize g j = (g+1)^(2^j) := by
  induction j with
  | zero => simp [jumpSize,Nat.add_comm]
  | succ j ih =>
    rw [jumpSize,Nat.pow_succ 2,Nat.pow_mul,← ih,Nat.pow_two,combine]
    grind

#print axioms SuperCA.Geometric.skip_exact
#print axioms SuperCA.Geometric.doubled
end SuperCA.Geometric
