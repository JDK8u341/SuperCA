import Bend
set_option autoImplicit false
set_option maxHeartbeats 1800000
namespace Region.Bend
open Space Band Road

structure Scheme where
  warp : Warp
  plan : Plan
  deriving Inhabited,Repr

def Scheme.flat (s : Scheme) : Model := ⟨standard,s.plan⟩
def Scheme.ok (s : Scheme) := s.warp.unit && Band.valid s.plan && central s.plan.vert

theorem flat_ok {s : Scheme} (h : s.ok = true) : s.flat.ok = true := by
  rw [Scheme.ok,Bool.and_eq_true,Bool.and_eq_true] at h
  rw [Model.ok,Bool.and_eq_true]
  exact ⟨grid_ok,h.1.2⟩

theorem keepSide {s : Scheme} (h : s.ok = true) (k i j : Int) (hk : 0 ≤ k) :
    Side j (fold2 s.plan k i j).2 := by
  rw [Scheme.ok,Bool.and_eq_true,Bool.and_eq_true] at h
  have ok := (facts h.1.2).2.2.2.2.2
  unfold fold2
  split
  · exact preserves h.2 ok _ _ hk
  split
  · next hi =>
    have a := (facts h.1.2).1
    have u : (i-s.plan.cut)/s.plan.a ≤ k := by
      rw [Int.ediv_le_iff_le_mul (by omega)]
      rw [Int.mul_add,Int.mul_one,Int.mul_comm] at hi
      omega
    exact preserves h.2 ok _ _ (by omega)
  · exact ⟨Iff.rfl,Iff.rfl⟩

def refPoint (s : Scheme) (k : Int) (p : P) :=
  undo s.warp (basePoint s.flat k (turn s.warp p))

theorem patch {s : Scheme} (hs : s.ok = true) {n : Int} (hn : 1 ≤ n) (p : P) :
    ∃ q : P, ∀ e : P, -1 ≤ e.x ∧ e.x ≤ 1 → -1 ≤ e.y ∧ e.y ≤ 1 →
      ∀ k : Int, Age 1 n k →
        refPoint s k (add p e) = refPoint s (k-1) (add q e) := by
  have ⟨⟨hw,valid⟩,_⟩ := (show (s.warp.unit = true ∧ Band.valid s.plan = true) ∧
      central s.plan.vert = true by simpa only [Scheme.ok,Bool.and_eq_true] using hs)
  let x := turn s.warp p
  let i := (standard.tile x).1
  let j := (standard.tile x).2
  obtain ⟨a,b,act⟩ := pullPlan valid hn i j
  have middle := act i j (by unfold Near; omega) (by unfold Near; omega) n (by unfold Age; omega)
  have sign : Side j (j-b) := by
    have hi := keepSide hs n i j (by omega)
    have lo := keepSide hs (n-1) (i-a) (j-b) (by omega)
    rw [middle] at hi
    unfold Side at *
    omega
  let q := undo s.warp (standard.slide x (-a) (-b))
  refine ⟨q,?_⟩
  intro e hx hy k hk
  obtain ⟨u,v⟩ := neighbors hw p e hx hy
  have ex := act _ _ u v k hk
  have shift : turn s.warp (add q e) =
      standard.slide (turn s.warp (add p e)) (-a) (-b) := by
    have dy := (vector hw e hx hy).2
    have y : j = x.y := by unfold j; rw [whereIs]
    rw [y] at sign
    have eq := absOffset sign dy
    rw [turn_add,turn_add]
    simp only [q,turn_undo hw,stride,← Int.sub_eq_add_neg,← show x = turn s.warp p from rfl]
    ext <;> simp only <;> omega
  rw [refPoint,refPoint,shift]
  exact congrArg (undo s.warp) (slide_copy (m := s.flat) grid_ok k _ a b ex)

def picture (s : Scheme) (period : Nat) (f : Nat → Board) (t : Nat) : Board :=
  fun x y =>
    let q := refPoint s (t/period : Nat) ⟨x,y⟩
    f (t%period) q.x q.y

theorem transition {m : Scheme} (hm : m.ok = true) {period : Nat} (hp : 0 < period)
    (f : Nat → Board) (s : Nat) (prev : step (picture m period f s) = picture m period f (s+1)) :
    step (picture m period f (s+period)) = picture m period f (s+period+1) := by
  funext x y
  let p : P := ⟨x,y⟩
  let n : Int := ((s/period : Nat) : Int)+1
  have h0 := Int.natCast_nonneg (s/period)
  obtain ⟨q,h⟩ := patch hm (n := n) (by unfold n; omega) p
  have copy (r : Nat) (hr : s ≤ r ∧ r ≤ s+1) (e : P)
      (hx : -1 ≤ e.x ∧ e.x ≤ 1) (hy : -1 ≤ e.y ∧ e.y ≤ 1) :
      picture m period f (r+period) (p.x+e.x) (p.y+e.y) =
      picture m period f r (q.x+e.x) (q.y+e.y) := by
    have hdiv : Age 1 n (((r+period)/period : Nat) : Int) := by
      have bound := wrapRange s period hp
      have l := Nat.div_le_div_right (c := period) hr.1
      have u := Nat.div_le_div_right (c := period) hr.2
      unfold Age n
      rw [Nat.add_div_right r hp,Int.natCast_add,Int.natCast_one]
      omega
    have eq := h e hx hy _ hdiv
    rw [Nat.add_div_right r hp,Int.natCast_add,Int.natCast_one,Int.add_sub_cancel] at eq
    simp only [picture,Nat.add_mod_right,Nat.add_div_right _ hp,Int.natCast_add,Int.natCast_one]
    simp only [add] at eq
    rw [eq]
  have first := stepCongr (picture m period f (s+period)) (picture m period f s) p q
    (fun i j hi hj => copy s (by omega) ⟨i,j⟩ hi hj)
  have last := copy (s+1) (by omega) ⟨0,0⟩ (by simp) (by simp)
  simp only [Int.add_zero] at last
  rw [show s+period+1=s+1+period by omega]
  exact first.trans ((congrFun (congrFun prev q.x) q.y).trans last.symm)

theorem induction_all {m : Scheme} (hm : m.ok = true) {period : Nat} (hp : 0 < period)
    {f : Nat → Board} (early : ∀ r : Nat, r < period →
      step (picture m period f r) = picture m period f (r+1)) (s : Nat) :
    step (picture m period f s) = picture m period f (s+1) := by
  induction s using Nat.strongRecOn with
  | ind s ih =>
    by_cases small : s < period
    · exact early s small
    · have h := transition hm hp f (s-period) (ih _ (by omega))
      rwa [Nat.sub_add_cancel (by omega)] at h

#print axioms Region.Bend.induction_all
end Region.Bend
