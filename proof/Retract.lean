import Reflected
set_option autoImplicit false
set_option maxHeartbeats 1800000
namespace Region.Corridor
open Band Road Space Layer

def EmptyLater (m : Model) (xs : List P) :=
  ∀ p : P, ∃ k : Nat, ∀ n : Nat, k ≤ n → p ∉ Band.expand m xs n

theorem finiteEmpty {m : Model} {xs : List P} (away : EmptyLater m xs) (ys : List P) :
    ∃ k : Nat, ∀ n : Nat, k ≤ n → ∀ p ∈ ys, p ∉ Band.expand m xs n := by
  induction ys with
  | nil => exact ⟨0,by simp⟩
  | cons p ps ih =>
    obtain ⟨a,h⟩ := ih
    obtain ⟨b,u⟩ := away p
    refine ⟨a+b,?_⟩
    intro n hn q hq
    rcases List.mem_cons.mp hq with rfl|mem
    · exact u n (by omega)
    · exact h n (by omega) q mem

def boundary : Road → Int
  | last _ => 0
  | gap _ c _ _ => c

-- Looking backwards down the left road at x=X-na, either the point
-- runs past the outermost copy (so its folded x cannot be in the finite
-- root), or its folded x has a representative at a fixed column.
theorem retract {r : Road} {cut : Int} (ok : leftOK cut r = true)
    (X a B : Int) (start : boundary r ≤ X)
    (n : Nat) (big : X+B < n)
    (root : -B ≤ r.fold n (X-(n:Int)*a)) :
    r.fold n (r.fold n (X-(n:Int)*a)) = r.fold n (X-(n:Int)*a) := by
  cases r with
  | last v =>
    have hv : v = 0 := of_decide_eq_true ok
    simp [fold,hv]
  | gap v c e tail =>
    cases tail with
    | gap => contradiction
    | last w =>
      simp only [leftOK,decide_eq_true_eq] at ok
      obtain ⟨hv,rfl,rfl,hc⟩ := ok
      change c ≤ X at start
      let x := X-(n:Int)*a
      have le : c+n*v ≤ x := by
        by_cases hit : x < c+n*v
        · change -B ≤ fold n x (gap v c 2 (last 0)) at root
          rw [fold,ite_eq_left hit] at root
          have positive : 0 < a+v := by
            by_cases nonpos : a+v ≤ 0
            · have h := Int.mul_nonpos_of_nonneg_of_nonpos (Int.natCast_nonneg n) nonpos
              rw [Int.mul_add] at h
              unfold x at hit
              omega
            · omega
          have h := Int.mul_le_mul_of_nonneg_left (show 1 ≤ a+v by omega) (Int.natCast_nonneg n)
          rw [Int.mul_add,Int.mul_one] at h
          unfold x at root
          omega
        · omega
      have nonpos := Int.mul_nonpos_of_nonneg_of_nonpos (Int.natCast_nonneg n) (by omega : v ≤ 0)
      by_cases high : x < c+(0-v)+2
      · let z := (x-(n:Int)*v-c)%(0-v)
        have lowZ : 0 ≤ z := Int.emod_nonneg _ (by omega)
        have highZ : z < 0-v := Int.emod_lt_of_pos _ (by omega)
        have first : fold n x (gap v c 2 (last 0)) = c+z := by
          simp only [fold,speed,Int.mul_zero,Int.add_zero,ite_eq_right (Int.not_lt.mpr le),ite_eq_left high]
          rfl
        change fold n (fold n x _) _ = fold n x _
        rw [first]
        have aux : c+z-(n:Int)*v-c = z+(n:Int)*(0-v) := by grind
        simp only [fold,speed,Int.mul_zero,Int.add_zero]
        rw [ite_eq_right (by omega),ite_eq_left (by omega),aux,Int.add_mul_emod_self_right,
          Int.emod_eq_of_lt lowZ highZ]
      · have first : fold n x (gap v c 2 (last 0)) = x := by
          simp only [fold,speed,Int.mul_zero,Int.add_zero,ite_eq_right (Int.not_lt.mpr le),
            ite_eq_right high,Int.sub_zero]
        change fold n (fold n x _) _ = fold n x _
        rw [first,first]

theorem equalFold {m : Model} (hm : m.ok = true) (p : P) (n : Nat) (a b : Int)
    (eq : fold2 m.plan n ((m.grid.tile p).1+a) (m.grid.tile p).2 =
          fold2 m.plan n ((m.grid.tile p).1+b) (m.grid.tile p).2) :
    basePoint m n (m.grid.slide p a 0) = basePoint m n (m.grid.slide p b 0) := by
  simp only [basePoint,slide_tile (Bool.and_eq_true_iff.mp hm).1,Int.add_zero,eq,slide_add,Int.zero_add]
  congr 1
  omega

theorem noNegativeRay {m : Model} {xs : List P} (hm : m.ok = true) (away : EmptyLater m xs)
    (p : P) (start : boundary m.plan.left ≤ (m.grid.tile p).1) :
    ¬∃ k : Nat, ∀ n : Nat, k ≤ n → m.grid.slide p (-(n*m.plan.a)) 0 ∈ Band.expand m xs n := by
  rintro ⟨k,path⟩
  let X := (m.grid.tile p).1
  let Y := (m.grid.tile p).2
  let point := fun q => m.grid.slide p ((m.grid.tile q).1-X) 0
  obtain ⟨s,empty⟩ := finiteEmpty away (xs.map point)
  obtain ⟨B,_,bound⟩ := box (fun q => (m.grid.tile q).1) xs
  have hg := (Bool.and_eq_true_iff.mp hm).1
  obtain ⟨ha,_,_,hl,_,_⟩ := facts (Bool.and_eq_true_iff.mp hm).2
  obtain ⟨j,big⟩ := eventually 0 m.plan.a (X-m.plan.cut+2) (by omega)
  let n := s+k+j+(X+B+1).toNat
  let x := X-(n:Int)*m.plan.a
  let q := m.grid.slide p (-(n*m.plan.a)) 0
  let z := basePoint m n q
  have small : x < m.plan.cut-2 := by
    have := big n (by unfold n; omega)
    unfold x; omega
  have hit : z ∈ xs := (Band.mem_expand hm _ _ _).mp (path n (by unfold n; omega))
  have pos : (m.grid.tile z).1 = m.plan.left.fold n x := by
    unfold z q
    rw [folded hm,slide_tile hg]
    simp only [← Int.sub_eq_add_neg,Int.add_zero]
    change (fold2 m.plan n x Y).1 = _
    rw [fold2,ite_eq_left small]
  have lo : -B ≤ m.plan.left.fold n x := by rw [← pos]; exact (bound z hit).1
  have fixed := retract hl X m.plan.a B start n (by unfold n; omega) lo
  apply empty n (by unfold n; omega) (point z) (List.mem_map.mpr ⟨_,hit,rfl⟩)
  rw [Band.mem_expand hm]
  have eq : basePoint m n q = basePoint m n (point z) := by
    unfold q point
    apply equalFold hm
    rw [pos,show (m.grid.tile p).1 + (m.plan.left.fold n x-X) = m.plan.left.fold n x by
        unfold X; omega,show (m.grid.tile p).1+ -(n*m.plan.a) = x by unfold x X; omega]
    have less := (left_bound hl n x).mpr small
    rw [fold2,ite_eq_left small,fold2,ite_eq_left less,fixed]
  rw [← eq]
  exact hit

#print axioms Region.Corridor.noNegativeRay
end Region.Corridor
