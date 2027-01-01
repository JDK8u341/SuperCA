import Inside
set_option autoImplicit false
set_option maxHeartbeats 2800000
namespace Inside
open Space Region Region.Layer

def X (p : P) := ((p.x-32).natAbs : Int)
def Y (p : P) := ((p.y-32).natAbs : Int)
def Inner (n : Nat) (p : P) := X p ≤ 40+2*(n:Int) ∧ Y p ≤ 45+2*(n:Int) ∧
    (10 ≤ X p → X p+Y p ≤ 44+2*(n:Int))
def Corner (n : Nat) (p : P) :=
    23+n ≤ X p ∧ X p ≤ 26+n ∧ 22+n ≤ Y p ∧ Y p ≤ 24+n

instance (n : Nat) (p : P) : Decidable (Inner n p) := by unfold Inner; infer_instance

theorem finiteBound : (bodyCells.all fun p => decide (Inner 0 p)) = true := by native_decide

theorem box (n : Nat) (p : P) (hp : onCell (coreAt n) p) : Inner n p := by
  induction n generalizing p with
  | zero =>
    rw [coreAt,Nat.mul_zero,run] at hp
    exact of_decide_eq_true (List.all_eq_true.mp finiteBound p ((live_spec _ p).mp hp))
  | succ n ih =>
    have hc : valid grid = true := by decide
    by_cases big : grid.hx < idx (ix grid p)
    · obtain ⟨u,side,hcap,hidx⟩ := axis_back _ _ (by decide : 0 ≤ grid.hx) big
      have e : signature (n+1) p = signature n (move grid p u 0) := by
        simp only [signature,key,move_ix hc,move_iy hc,Int.natCast_succ,
          Int.add_zero,hcap,hidx,move_add,Int.zero_add]
        congr 1
        · congr 1; omega
        · omega
      have a := ih _ ((same e).mp hp)
      simp [Inner,X,Y,ix,Chart.d,det,move,sub,add,scale,grid,idx] at big hidx a ⊢
      rcases side with rfl|rfl <;> split at big <;> split at hidx <;> omega
    by_cases tall : grid.hy < idx (iy grid p)
    · obtain ⟨u,side,hcap,hidx⟩ := axis_back _ _ (by decide : 0 ≤ grid.hy) tall
      have e : signature (n+1) p = signature n (move grid p 0 u) := by
        simp only [signature,key,move_ix hc,move_iy hc,Int.natCast_succ,
          Int.add_zero,hcap,hidx,move_add,Int.zero_add]
        congr 1
        · congr 1; omega
        · omega
      have a := ih _ ((same e).mp hp)
      simp [Inner,X,Y,move,add,scale,grid] at a ⊢
      rcases side with rfl|rfl <;> omega
    have e : signature (n+1) p = signature n p := by
      simp only [signature,key,Chart.pad,Int.natCast_succ]
      congr 1
      omega
    have a := ih _ ((same e).mp hp)
    unfold Inner at *
    omega

def inCorner (a : P × P) := decide (
    (23 ≤ a.1.x-32 ∧ a.1.x-32 ≤ 26 ∧ a.2.x = 1 ∨
      -26 ≤ a.1.x-32 ∧ a.1.x-32 ≤ -23 ∧ a.2.x = -1) ∧
    (22 ≤ a.1.y-32 ∧ a.1.y-32 ≤ 24 ∧ a.2.y = 1 ∨
      -24 ≤ a.1.y-32 ∧ a.1.y-32 ≤ -22 ∧ a.2.y = -1))

theorem shipCheck : ships.all inCorner = true := by native_decide
theorem region (n : Nat) (p : P) (hp : onCell (state n) p) : Inner n p ∨ Corner n p := by
  rcases (split n p).mp hp with h|⟨a,h,rfl⟩
  · exact .inl (box n p h)
  have e := List.all_eq_true.mp shipCheck a h
  rw [inCorner,decide_eq_true_eq] at e
  right
  simp only [Corner,X,Y,tip,add,scale]
  rcases e with ⟨⟨_,_,x⟩|⟨_,_,x⟩,⟨_,_,y⟩|⟨_,_,y⟩⟩ <;> rw [x,y] <;>
    simp only [Int.mul_neg,Int.mul_one] <;> omega

#print axioms Inside.region
end Inside
