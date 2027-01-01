import Flood
set_option autoImplicit false
set_option maxHeartbeats 1800000
namespace Inside
open Space Region Region.Layer

def facing (a : Int) := if a < 0 then -1 else 1
theorem signs_facing (a : Int) : facing a ∈ signs := by unfold facing; split <;> simp [signs]
theorem abs_facing (a : Int) : a*facing a = mag a := by
  unfold facing mag
  split <;> simp <;> omega

theorem boundHull {n : Nat} {p : P} (live : onCell (state n) p)
    (a b : Int) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    a*X p + b*Y p ≤ a*(40+2*(n:Int))+b*4+2*(a+b) ∨
    a*X p + b*Y p ≤ a*7+b*(45+2*(n:Int))+2*(a+b) := by
  rcases region n p live with u|v
  · by_cases thin : X p < 10
    · right
      have i := Int.mul_le_mul_of_nonneg_left (by omega : X p ≤ 9) ha
      have j := Int.mul_le_mul_of_nonneg_left u.2.1 hb
      omega
    obtain ⟨small,low,wide⟩ := u
    have slim := wide (by omega)
    by_cases bigger : b ≤ a
    · left
      have u := Int.mul_le_mul_of_nonneg_left small (show 0 ≤ a-b by omega)
      have v := Int.mul_le_mul_of_nonneg_left slim hb
      rw [Int.sub_mul,Int.sub_mul] at u
      rw [Int.mul_add] at v
      rw [show b*(44+2*(n:Int)) = b*(40+2*(n:Int))+4*b by grind] at v
      omega
    · right
      have u := Int.mul_le_mul_of_nonneg_left low (show 0 ≤ b-a by omega)
      have v := Int.mul_le_mul_of_nonneg_left slim ha
      rw [Int.sub_mul,Int.sub_mul] at u
      rw [Int.mul_add] at v
      rw [show a*(44+2*(n:Int)) = a*(45+2*(n:Int))-a by grind] at v
      omega
  · have u := Int.mul_le_mul_of_nonneg_left v.2.1 ha
    have w := Int.mul_le_mul_of_nonneg_left v.2.2.2 hb
    have x := Int.mul_nonneg ha (Int.natCast_nonneg n)
    have y := Int.mul_nonneg hb (Int.natCast_nonneg n)
    simp only [Int.mul_add,← Int.mul_assoc,Int.mul_right_comm a 2,Int.mul_right_comm b 2] at u w ⊢
    by_cases slope : 2*b ≤ a
    · have more := Int.mul_le_mul_of_nonneg_right slope (Int.natCast_nonneg n)
      rw [Int.mul_assoc] at more
      left
      omega
    · omega

theorem noGap {n : Nat} {h : P} {A : P → Prop} (j : Joined n h A)
    (mid : A middle) (q : P) (hq : onCell (state n) q) : A q := by
  let a := mag h.x
  let b := mag h.y
  let x := facing h.x
  let y := facing h.y
  have ha : 0 ≤ a := Int.natCast_nonneg _
  have hb : 0 ≤ b := Int.natCast_nonneg _
  have edges := j.edges mid x y (signs_facing _) (signs_facing _)
  have ex : proj h (edgeX x y n) = proj h middle + a*(40+2*(n:Int))+b*4 := by
    have vx : h.x*x = a := abs_facing _
    have vy : h.y*y = b := abs_facing _
    simp only [proj,edgeX,walk,across,add,scale,middle]
    grind
  have ey : proj h (edgeY x y n) = proj h middle + a*7+b*(45+2*(n:Int)) := by
    have vx : h.x*x = a := abs_facing _
    have vy : h.y*y = b := abs_facing _
    simp only [proj,edgeY,walk,vertical,add,scale,middle]
    grind
  have l : proj h q ≤ proj h middle + a*X q + b*Y q := by
    have i := projPart h.x (q.x-32) (X q) (by unfold X; omega)
    have k := projPart h.y (q.y-32) (Y q) (by unfold Y; omega)
    rw [Int.mul_sub] at i k
    simp only [proj,middle,a,b]
    omega
  have size : one h = a+b := rfl
  rcases boundHull hq a b ha hb with u|v
  · exact j _ _ edges.1 hq (by rw [ex,size]; omega)
  · exact j _ _ edges.2 hq (by rw [ey,size]; omega)

def NonemptyBoard (b : Board) := ∃ p : P, onCell b p

-- The separating line and its normal are arbitrary, even if chosen anew
-- in each cycle. Every such split of the entire board has an empty side.
theorem unsplit (n : Nat) {a b : Board} {h : P} (eq : state n = union a b)
    (sep : Separated h a b) (na : NonemptyBoard a) (nb : NonemptyBoard b) : False := by
  have either (p : P) : onCell (state n) p ↔ onCell a p ∨ onCell b p := by
    rw [onCell,eq,union,Bool.or_eq_true]
  obtain ⟨p,hp⟩ := na
  obtain ⟨q,hq⟩ := nb
  rcases (either _).mp (centerAlive n) with hi|lo
  · let d : P := ⟨-h.x,-h.y⟩
    have hd (z : P) : proj d z = -proj h z := by simp only [d,proj,Int.neg_mul]; omega
    have norm : one d = one h := by simp [one,d]
    have conn : Joined n d (onCell a) := by
      intro x y ax hy bound
      rcases (either y).mp hy with ay|byy
      · exact ay
      · have := sep x y ax byy
        rw [hd,hd,norm] at bound
        omega
    have x := sep q q (noGap conn hi q ((either _).mpr (.inr hq))) hq
    unfold one at x
    omega
  · have conn : Joined n h (onCell b) := by
      intro x y bx hy bound
      rcases (either y).mp hy with ay|byy
      · have := sep y x ay bx
        omega
      · exact byy
    have x := sep p p hp (noGap conn lo p ((either _).mpr (.inl hp)))
    unfold one at x
    omega

#print axioms Inside.unsplit
end Inside
