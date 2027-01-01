-- A certified growing region on each side of a strictly opening wall
-- is a constructive counterexample to the entire single-chart language,
-- including extensions by any finite family of translating objects.
import NoSingle
import MosaicInput
set_option autoImplicit false
set_option maxHeartbeats 2200000
namespace Region.Mosaic
open Space Corridor
open Layer (proj union union_run)

theorem heavy {f : Poly} (h : 0 < f.second) (n : Nat) : choose2 n ≤ f.eval n := by
  have a := Nat.mul_le_mul_right (choose2 n) h
  rw [Nat.one_mul] at a
  unfold Poly.eval
  omega

theorem dominates (u v k : Nat) (hk : 2*(u+v+1) ≤ k) :
    u+v*k < choose2 k := by
  have e := Nat.mul_le_mul_right k hk
  have g := Nat.mul_le_mul_left u (show 1 ≤ k by omega)
  rw [Nat.mul_one] at g
  have eq : 2*(u+v+1)*k = 2*(u*k)+2*(v*k)+2*k := by grind
  rw [eq] at e
  have := twiceChoose k
  omega

theorem later (s p A D : Nat) (hp : 0 < p) (limit : Int) :
    ∃ T : Nat, ∀ t : Nat, T ≤ t → ∃ r k : Nat, r < p ∧
      t = s+(r+k*p) ∧ limit < k ∧ A+D*t < choose2 k := by
  let u := A+D*(s+p)
  let v := D*p
  let M := limit.toNat+1+2*(u+v+1)
  refine ⟨s+M*p,?_⟩
  intro t ht
  let k := (t-s)/p
  let r := (t-s)%p
  have big : M ≤ k := (Nat.le_div_iff_mul_le hp).mpr (by omega)
  have hr : r < p := Nat.mod_lt _ hp
  have eq : t = s+(r+k*p) := by
    unfold r k
    rw [Nat.mul_comm,Nat.add_comm ((t-s)%p),Nat.div_add_mod]
    omega
  unfold M at big
  refine ⟨r,k,hr,eq,by omega,?_⟩
  have a := dominates u v k (by omega)
  have h := Nat.mul_le_mul_left D (show t ≤ s+p+k*p by omega)
  have e : A+D*(s+p+k*p)=u+v*k := by unfold u v; grind
  omega

structure TwoSides (b : Board) (h : P) : Prop where
  claim : ∀ R : Int, ∀ A D : Nat, ∃ T : Nat, ∀ t : Nat, T ≤ t →
    ∃ xs ys : List P, xs.Nodup ∧ ys.Nodup ∧ A+D*t < xs.length ∧ A+D*t < ys.length ∧
    run b t = union (live xs) (live ys) ∧
    (∀ x ∈ xs, R < proj h x) ∧ (∀ y ∈ ys, proj h y < -R)

theorem two {xs : List P} {z : Pack} (ok : verify xs z = true)
    {a : Chain} {w : Wall} {cs : Chain} (split : z.body = .join a w cs)
    (up : 0 < w.hi) (down : w.lo < 0) : TwoSides (live xs) w.h := by
  have hp := (verified ok).hp
  rw [verify,split] at ok
  simp only [test,Bool.and_eq_true,decide_eq_true_eq] at ok
  have high := solution ok.1.2
  have low := solution ok.2
  have sep := separated ok.1.1 high low
  constructor
  intro R A D
  obtain ⟨T,ht⟩ := later z.start z.period A D hp (max (R-w.level) (R+w.level))
  refine ⟨T,?_⟩
  intro t h
  obtain ⟨r,n,hr,e,k,rich⟩ := ht t h
  obtain ⟨us,nd,len,es⟩ := high.count r hr n
  obtain ⟨vs,nd',len',es'⟩ := low.count r hr n
  have hi := heavy (high.growth r hr) n
  have lo := heavy (low.growth r hr) n
  refine ⟨us,vs,nd,nd',by omega,by omega,?_,?_,?_⟩
  · rw [e,run_add,← Blocks.simCorrect,← root,Layer.cut_eq w.cut,union_run sep]
    congr 1
    · funext x y
      rw [Bool.eq_iff_iff,es ⟨x,y⟩,live_spec _ ⟨x,y⟩]
    · funext x y
      rw [Bool.eq_iff_iff,es' ⟨x,y⟩,live_spec _ ⟨x,y⟩]
  · intro x hx
    have h₁ := above_bound (high.bound w.above (by simp) r hr n) _ ((es x).mpr hx)
    have h₂ := Int.mul_le_mul_of_nonneg_left (show 1 ≤ w.hi by omega) (Int.natCast_nonneg n)
    rw [Int.mul_one] at h₂
    omega
  · intro y hy
    have h₁ := below_bound (low.bound w.below (by simp) r hr n) _ ((es' y).mpr hy)
    have h₂ := Int.mul_le_mul_of_nonneg_left (show w.lo ≤ -1 by omega) (Int.natCast_nonneg n)
    rw [Int.mul_neg,Int.mul_one] at h₂
    have : 0 ≤ one w.h := by unfold one; omega
    omega

theorem opens {b : Board} {h : P} (v : TwoSides b h) : Opens b h := by
  intro R
  obtain ⟨T,both⟩ := v.claim R 0 0
  refine ⟨T,?_⟩
  intro t ht p hp
  obtain ⟨_,_,_,_,_,_,e,a,b⟩ := both t ht
  rw [e] at hp
  simp only [onCell,union,Bool.or_eq_true,live_spec] at hp
  exact hp.elim (fun l => .inr (a _ l)) (fun r => .inl (b _ r))

theorem rich {b : Board} {h : P} (v : TwoSides b h) : Rich b h ∧ Rich b (opposite h) := by
  constructor <;> intro A D <;> obtain ⟨T,both⟩ := v.claim 0 A D <;> refine ⟨T,?_⟩ <;>
    intro t ht <;> obtain ⟨xs,ys,l,r,u,w,eq,a,d⟩ := both t ht
  · refine ⟨ys,r,w,?_⟩
    intro q hq
    refine ⟨?_,by have := d q hq; omega⟩
    rw [eq,onCell,union,Bool.or_eq_true]
    exact .inr ((live_spec _ _).mpr hq)
  · refine ⟨xs,l,u,?_⟩
    intro q hq
    refine ⟨?_,by rw [Corridor.flip]; have := a q hq; omega⟩
    rw [eq,onCell,union,Bool.or_eq_true]
    exact .inl ((live_spec _ _).mpr hq)

theorem strict {xs : List P} {z : Pack} (ok : verify xs z = true)
    {a : Chain} {w : Wall} {cs : Chain} (split : z.body = .join a w cs)
    (up : 0 < w.hi) (down : w.lo < 0) :
    (¬ HasChart (live xs)) ∧ ∀ y : Layer.Pack, Layer.verify xs y ≠ true := by
  have t := two ok split up down
  exact excludes (opens t) (rich t).1 (rich t).2

#print axioms Region.Mosaic.strict
end Region.Mosaic
