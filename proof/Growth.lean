-- Uniform growth bounds for the whole time series, even when phase
-- populations and their second differences do not agree with each other.
import Unified
set_option autoImplicit false
set_option maxHeartbeats 1800000
namespace SuperCA.Growth
open Space Region

def Quadratic (b : Board) : Prop :=
  ∃ T L U : Nat, 0 < L ∧ 0 < U ∧ ∀ t : Nat, T ≤ t → ∃ m : Nat,
    Population (run b t) m ∧ t*t ≤ L*m ∧ m ≤ U*(t*t)

theorem bounded (a : Nat → Nat) (p : Nat) :
    ∃ u : Nat, 0 < u ∧ ∀ i : Nat, i < p → a i ≤ u := by
  induction p with
  | zero => exact ⟨1,by decide,by intro i hi; omega⟩
  | succ p ih =>
    obtain ⟨u,hu,h⟩ := ih
    refine ⟨u+a p,by omega,fun i hi => ?_⟩
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with rfl|lt
    · omega
    · have := h i lt; omega

def coeff (q : Poly) := q.base+q.first+q.second

theorem cycles (q : Poly) {n : Nat} (hp : 0 < q.second) (hn : 2 ≤ n) :
    n*n ≤ 4*q.eval n ∧ q.eval n ≤ coeff q*(n*n) := by
  have a := twiceChoose n
  have b := Nat.mul_le_mul_right n hn
  have c := Nat.le_mul_of_pos_left (choose2 n) hp
  unfold coeff Poly.eval
  constructor
  · omega
  · rw [Nat.add_mul,Nat.add_mul]
    exact Nat.add_le_add (Nat.add_le_add (Nat.le_mul_of_pos_right _ (by omega))
      (Nat.mul_le_mul_left _ (by omega))) (Nat.mul_le_mul_left _ (by omega))

theorem bounds {s p r n : Nat} (hp : 0 < p) (hr : r < p)
    (ht : s+2*p ≤ s+(r+n*p)) (q : Poly) (hq : 0 < q.second) :
    let t := s+(r+n*p)
    t*t ≤ ((s+2*p)*(s+2*p)*4)*q.eval n ∧ q.eval n ≤ coeff q*(t*t) := by
  have hn : 2 ≤ n := by
    apply Classical.byContradiction
    intro lo
    have := Nat.mul_le_mul_right p (show n ≤ 1 by omega)
    omega
  have high : s+(r+n*p) ≤ (s+2*p)*n := by
    rw [Nat.add_mul,Nat.mul_assoc,Nat.mul_comm p n]
    have := Nat.le_mul_of_pos_right s (by omega : 0 < n)
    have := Nat.le_mul_of_pos_left p (by omega : 0 < n)
    omega
  have low : n ≤ s+(r+n*p) := by
    have := Nat.le_mul_of_pos_right n hp
    omega
  have c := cycles q hq hn
  refine ⟨Nat.le_trans (Nat.mul_le_mul high high) ?_,
    Nat.le_trans c.2 (Nat.mul_le_mul_left _ (Nat.mul_le_mul low low))⟩
  rw [show (s+2*p)*n*((s+2*p)*n) = (s+2*p)*(s+2*p)*(n*n) by grind,
      Nat.mul_assoc ((s+2*p)*(s+2*p))]
  exact Nat.mul_le_mul_left _ c.1

theorem exact {b : Board} {s p : Nat} {a : Nat → Poly} (hp : 0 < p)
    (h : ∀ r : Nat, r < p → 0 < (a r).second ∧ ∀ n : Nat,
       Population (run b (s+(r+n*p))) ((a r).eval n)) : Quadratic b := by
  obtain ⟨u,hu,upper⟩ := bounded (fun i => coeff (a i)) p
  have hT : 0 < s+2*p := by omega
  refine ⟨s+2*p,(s+2*p)*(s+2*p)*4,u,Nat.mul_pos (Nat.mul_pos hT hT) (by decide),
    hu,fun t ht => ?_⟩
  let r := (t-s)%p
  let n := (t-s)/p
  have hr : r < p := Nat.mod_lt _ hp
  have e : s+(r+n*p) = t := by
    unfold r n
    rw [Nat.mul_comm ((t-s)/p),Nat.mod_add_div,Nat.add_sub_of_le (by omega)]
  rw [← e] at ht ⊢
  have c := bounds hp hr ht (a r) (h r hr).1
  exact ⟨_,(h r hr).2 n,c.1,Nat.le_trans c.2 (Nat.mul_le_mul_right _ (upper r hr))⟩

theorem certified {xs : List P} {w : Program} (ok : SuperCA.check xs w = true) :
    Quadratic (live xs) := by
  have h := check_sound ok
  apply exact (s := start w) (a := fun r => SuperCA.weights xs r w) h.pos
  exact fun r hr => ⟨(h.growth r hr).1,fun n => ((h.growth r hr).2 n).1⟩

#print axioms SuperCA.Growth.certified
end SuperCA.Growth
