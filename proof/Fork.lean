-- Two front velocities with an opening empty wedge. The only geometric
-- restrictions here are on the model. No board or phase data are fixed.
import BandInput
set_option autoImplicit false
set_option maxHeartbeats 1800000
namespace Region.Fork
open Space Band Road

structure Scheme where
  grid : Grid
  a : Int
  cut : Int
  vert : Road
  gap : Int
  fast : Int
  hinge : Int
  split : Int
  slope : Int
  deriving Inhabited, Repr

def Scheme.plan (s : Scheme) : Plan :=
  ⟨s.a,s.cut,.last 0,.gap s.a s.gap (s.a+2) (.last s.fast),s.vert⟩

def Scheme.flat (s : Scheme) : Model := ⟨s.grid,s.plan⟩

def Scheme.ok (s : Scheme) : Bool :=
  s.flat.ok && decide (s.a < s.fast ∧ 0 < s.slope ∧ s.cut+s.a ≤ s.hinge ∧ s.hinge+4 ≤ s.gap)

structure Good (s : Scheme) : Prop where
  model : s.flat.ok = true
  grid : Region.valid s.grid.chart = true
  vert : s.vert.ok 2 = true
  slow : 2 ≤ s.a
  fast : s.a < s.fast
  up : 0 < s.slope
  left : s.cut+s.a ≤ s.hinge
  right : s.hinge+4 ≤ s.gap

theorem good {s : Scheme} (h : s.ok = true) : Good s := by
  rw [Scheme.ok,Bool.and_eq_true,decide_eq_true_eq] at h
  have ⟨g,p⟩ := Bool.and_eq_true_iff.mp h.1
  obtain ⟨a,_,_,_,_,v⟩ := facts p
  exact ⟨h.1,g,v,a,h.2.1,h.2.2.1,h.2.2.2.1,h.2.2.2.2⟩

def width (s : Scheme) (k x : Int) := s.slope * max 0 (x-s.hinge-k*s.a)
def jump (s : Scheme) := s.slope * (s.fast-s.a)

-- Inverting the embedding is partial. An empty wedge is a geometric
-- assertion that those cells are dead, even for nonempty input phases.
def down (y0 w y : Int) : Option Int :=
  if y < y0 then some y else if y0+w ≤ y then some (y-w) else none

def up (y0 w y : Int) := if y < y0 then y else y+w

theorem widthPositive {s : Scheme} (h : Good s) (k x : Int) : 0 ≤ width s k x :=
  Int.mul_nonneg (Int.le_of_lt h.up) (by omega)

theorem down_up {w : Int} (hw : 0 ≤ w) (y0 y : Int) :
    down y0 w (up y0 w y) = some y := by
  unfold up down
  split <;> grind

theorem down_spec {y0 w y z : Int} (hw : 0 ≤ w) :
    down y0 w y = some z ↔ up y0 w z = y := by
  constructor
  · unfold down up
    grind
  · intro eq
    rw [← eq,down_up hw]

def address (s : Scheme) (k x y : Int) : Option (Int × Int) :=
  (down s.split (width s k x) y).map (fold2 s.plan k x)

theorem noOpening {s : Scheme} (h : Good s) {k x : Int} (hk : 0 ≤ k)
    (hx : x < s.cut+s.a) (y : Int) :
    address s k x y = some (fold2 s.plan k x y) := by
  have := Int.mul_nonneg hk (show 0 ≤ s.a by have := h.slow; omega)
  have := h.left
  have eq : width s k x = 0 := by
    rw [width,show max 0 (x-s.hinge-k*s.a) = 0 by omega,Int.mul_zero]
  have d := down_up (w := 0) (by decide) s.split y
  simp [up] at d
  rw [address,eq,d]; rfl

-- Behind the moving hinge, all points of the patch use the same
-- transverse shift, including cells in the two-column overlap.
theorem back {s : Scheme} (h : Good s) {n i : Int} (hn : 1 ≤ n)
    (hi : i < s.cut+s.a-1) (j : Int) :
    ∃ b : Int, ∀ x y : Int, Near i x → Near j y → ∀ k : Int, Age 1 n k →
      address s k x y = address s (k-1) x (y-b) := by
  have hv : Band.valid s.plan = true := (Bool.and_eq_true_iff.mp h.model).2
  obtain ⟨b,shift⟩ := overlap s.vert h.vert n j hn
  refine ⟨b,?_⟩
  intro x y hx hy k hk
  unfold Near at hx
  unfold Age at hk
  have ha := h.slow
  rw [noOpening h (by omega) (by omega),noOpening h (by omega) (by omega)]
  simp only [fold2,Scheme.plan]
  by_cases lo : x < s.cut-2
  · simp only [ite_eq_left lo,fold,Int.mul_zero,Int.sub_zero,
      (shift y hy k (by unfold Age; omega)).1]
  · have h₀ := Int.mul_le_mul_of_nonneg_left (show 1 ≤ k by omega) (show 0 ≤ s.a by omega)
    have h₁ := Int.mul_le_mul_of_nonneg_left (show 1 ≤ k+1 by omega) (show 0 ≤ s.a by omega)
    rw [Int.mul_one] at h₀ h₁
    have m := nearCut hv (i := x) (by exact Int.le_of_not_gt lo) (by exact show x < s.cut+s.a by omega)
    simp only [Scheme.plan] at m
    simp only [lo,↓reduceIte,Int.sub_add_cancel,show x < s.cut+s.a*(k+1) by omega,
      show x < s.cut+s.a*k by omega]
    rw [(shift y hy (k-(x-s.cut)/s.a) (by unfold Age; omega)).1,
      show k-(x-s.cut)/s.a-1 = k-1-(x-s.cut)/s.a by omega]

-- Before the last overlap, moving back by a preserves the opening,
-- the partial inverse, and all normalized tile indices.
theorem slowFold {s : Scheme} (h : Good s) {k x : Int}
    (hx : s.cut+s.a-2 ≤ x) (bound : x < s.gap+(s.a+2)+k*s.fast)
    (y : Int) :
    fold2 s.plan k x y = fold2 s.plan (k-1) (x-s.a) y := by
  have ha := h.slow
  have eq : s.plan.right.fold k x = s.plan.right.fold (k-1) (x-s.a) := by
    exact low (tail := .last s.fast) h.fast bound
  unfold fold2
  simp only [show s.plan.a = s.a from rfl,show s.plan.cut = s.cut from rfl]
  rw [ite_eq_right (by omega : ¬ x < s.cut-2),ite_eq_right (by omega : ¬ x-s.a < s.cut-2),Int.sub_add_cancel]
  by_cases big : s.cut+s.a*(k+1) ≤ x
  · rw [Int.mul_add,Int.mul_one] at big
    rw [ite_eq_right (by rw [Int.mul_add,Int.mul_one]; omega),ite_eq_right (by omega),eq]
  · rw [Int.mul_add,Int.mul_one] at big
    rw [ite_eq_left (by rw [Int.mul_add,Int.mul_one]; omega),ite_eq_left (by omega)]
    have div : (x-s.a-s.cut)/s.a = (x-s.cut)/s.a - 1 := by
      rw [show x-s.a-s.cut = x-s.cut+(-1)*s.a by grind,
        Int.add_mul_ediv_right _ _ (by omega)]
      omega
    rw [div,Int.sub_mul,Int.one_mul]
    congr 1
    · omega
    · congr 1; omega

theorem slowAddress {s : Scheme} (h : Good s) {k x : Int}
    (hx : s.cut+s.a-2 ≤ x) (bound : x < s.gap+(s.a+2)+k*s.fast)
    (y : Int) :
    address s k x y = address s (k-1) (x-s.a) y := by
  have e : width s (k-1) (x-s.a) = width s k x := by
    unfold width
    rw [Int.sub_mul,Int.one_mul,show x-s.a-s.hinge-(k*s.a-s.a) = x-s.hinge-k*s.a by omega]
  rw [address,address,e]
  exact congrArg (fun f => Option.map f _) (funext (slowFold h hx bound))

end Region.Fork
