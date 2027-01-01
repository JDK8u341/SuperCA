-- A one-dimensional sequence of insertions with arbitrary ordered speeds.
-- Coordinates are tile indices. A single choice of speed must work for
-- an entire three-tile window and every age in a bounded interval.
import Lattice
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace Region.Band

inductive Road where
  | last (speed : Int)
  | gap (speed cut extra : Int) (tail : Road)
  deriving Inhabited, Repr

namespace Road

def speed : Road → Int
  | last v | gap v _ _ _ => v

def starts (a : Int) : Road → Bool
  | last _ => true
  | gap _ g _ _ => decide (a ≤ g)

def ok (skew : Int) : Road → Bool
  | last _ => true
  | gap v c e tail =>
    decide (v < tail.speed ∧ 2 ≤ e ∧ (2 + skew*v ≤ e ∧ 2 - skew*tail.speed ≤ e)) &&
    starts (c+(tail.speed-v)+e) tail && ok skew tail

def fold (k j : Int) : Road → Int
  | last v => j-k*v
  | gap v c e tail =>
    if j < c+k*v then j-k*v
    else if j < c+(tail.speed-v)+e+k*tail.speed then
      c + (j - k*v - c) % (tail.speed-v)
    else fold k j tail

def Age (skew n k : Int) := n ≤ k ∧ k ≤ n+skew

theorem gapWidth {n v w e s : Int} (hn : 1 ≤ n) (hvw : v < w)
    (he : 2 ≤ e) (hs : 2 + s*v ≤ e ∧ 2 - s*w ≤ e)
    {k m : Int} (hk : Age s n k) (hm : Age s n m) :
    m*v + (w-v) + 2 ≤ e + k*w := by
  unfold Age at hk hm
  by_cases hkm : k ≤ m
  · have h := Int.mul_nonneg (by omega : 0 ≤ k-1) (by omega : 0 ≤ w-v)
    have h₁ : (m-k)*v ≤ e-2 := by
      by_cases hv : 0 ≤ v
      · have := Int.mul_le_mul_of_nonneg_right (by omega : m-k ≤ s) hv
        omega
      · have := Int.mul_nonpos_of_nonneg_of_nonpos (by omega : 0 ≤ m-k) (by omega : v ≤ 0)
        omega
    rw [Int.sub_mul,Int.one_mul,Int.mul_sub] at h
    rw [Int.sub_mul] at h₁
    omega
  · have h := Int.mul_nonneg (by omega : 0 ≤ m-1) (by omega : 0 ≤ w-v)
    have h₁ : (k-m)*w ≥ 2-e := by
      by_cases hw : 0 ≤ w
      · have := Int.mul_nonneg (by omega : 0 ≤ k-m) hw
        omega
      · have := Int.mul_le_mul_of_nonneg_right (by omega : k-m ≤ s) (by omega : 0 ≤ -w)
        simp only [Int.mul_neg] at this
        omega
    rw [Int.sub_mul,Int.one_mul,Int.mul_sub] at h
    rw [Int.sub_mul] at h₁
    omega

theorem low {k v c e z : Int} {tail : Road}
    (hv : v < tail.speed) (h : z < c+e+k*tail.speed) :
    fold k z (gap v c e tail) = fold (k-1) (z-v) (gap v c e tail) := by
  simp only [fold,Int.sub_mul,Int.one_mul]
  rw [show z-v-(k*v-v)-c = z-k*v-c by omega]
  repeat' first | omega | split

theorem high {k v c e z : Int} {tail : Road} (h : c+k*v+(tail.speed-v) ≤ z)
    (ht : fold k z tail = fold (k-1) (z-tail.speed) tail) (hv : v < tail.speed) :
    fold k z (gap v c e tail) =
      fold (k-1) (z-tail.speed) (gap v c e tail) := by
  simp only [fold,Int.sub_mul,Int.one_mul]
  have eq : z-tail.speed-(k*v-v)-c = (z-k*v-c)-(tail.speed-v) := by omega
  rw [eq,Int.sub_emod_right]
  repeat' first | omega | split

theorem front {k z v c e : Int} {tail : Road} (hk : 0 ≤ k) (hv : v < tail.speed)
    (he : 0 ≤ e) (h : c+(tail.speed-v)+e+k*tail.speed ≤ z) :
    fold k z (gap v c e tail) = fold k z tail := by
  have := Int.mul_le_mul_of_nonneg_left (Int.le_of_lt hv) hk
  simp only [fold]
  rw [ite_eq_right (by omega),ite_eq_right (by omega)]

def Pull (r : Road) (k z a : Int) : Prop :=
  fold k z r = fold (k-1) (z-a) r ∧
  (a = r.speed ∨ ∀ b : Int, starts b r = true →
    b+k*r.speed ≤ z ∧ b+(k-1)*r.speed ≤ z-a)

theorem overlap (r : Road) {skew : Int} (hr : ok skew r = true) (n j : Int) (hn : 1 ≤ n) :
    ∃ a : Int, ∀ z : Int, Near j z → ∀ k : Int, Age skew n k → Pull r k z a := by
  induction r with
  | last v =>
    refine ⟨v,fun z _ k _ => ⟨?_,Or.inl rfl⟩⟩
    simp only [fold,Int.sub_mul,Int.one_mul]
    omega
  | gap v c e tail ih =>
    simp only [ok,Bool.and_eq_true,decide_eq_true_eq] at hr
    obtain ⟨⟨⟨hv,he,hs⟩,bound⟩,htail⟩ := hr
    by_cases h : ∀ m : Int, Age skew n m → c+m*v+(tail.speed-v) ≤ j-1
    · obtain ⟨a,ha⟩ := ih htail
      refine ⟨a,?_⟩
      intro z hz k hk
      have kpos : 1 ≤ k := by unfold Age at hk; omega
      have lower := h k hk
      unfold Near at hz
      obtain ⟨eq,right⟩ := ha z hz k hk
      rcases right with rfl|right
      · refine ⟨high (by omega) eq hv,Or.inr ?_⟩
        intro b hb
        simp only [starts,decide_eq_true_eq] at hb
        simp only [show speed (gap v c e tail) = v from rfl,Int.sub_mul,Int.one_mul]
        omega
      · have ⟨x,y⟩ := right _ bound
        refine ⟨?_,Or.inr ?_⟩
        · rw [front (by omega) hv (by omega) x,front (by omega) hv (by omega) y,eq]
        · intro b hb
          simp only [starts,decide_eq_true_eq] at hb
          have u := Int.mul_le_mul_of_nonneg_left (Int.le_of_lt hv) (show 0 ≤ k-1 by omega)
          simp only [show speed (gap v c e tail) = v from rfl]
          omega
    · have witness : ∃ m : Int, Age skew n m ∧ j-1 < c+m*v+(tail.speed-v) := by
        apply Classical.byContradiction
        intro contra
        apply h
        intro m hm
        by_cases small : j-1 < c+m*v+(tail.speed-v)
        · exact False.elim (contra ⟨m,hm,small⟩)
        · omega
      obtain ⟨m,hm,small⟩ := witness
      refine ⟨v,?_⟩
      intro z hz k hk
      unfold Near at hz
      have hw := gapWidth hn hv he hs hk hm
      exact ⟨low hv (by omega),Or.inl rfl⟩

#print axioms Region.Band.Road.overlap
end Road
end Region.Band
