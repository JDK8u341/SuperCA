import BandInput
set_option autoImplicit false
set_option maxHeartbeats 1800000
namespace Region.Bend
open Space Band Road

-- Rotate to an axis, translate by the seam and subtract |y| from x.
-- Both maps are bijections on the whole integer lattice.
structure Warp where
  e : P
  seam : Int
  deriving Inhabited,Repr

def Warp.unit (w : Warp) : Bool := decide (
  w.e = ⟨1,0⟩ ∨ w.e = ⟨-1,0⟩ ∨ w.e = ⟨0,1⟩ ∨ w.e = ⟨0,-1⟩)

def ax (w : Warp) (p : P) := w.e.x*p.x + w.e.y*p.y
def ay (w : Warp) (p : P) := w.e.x*p.y - w.e.y*p.x
def ab (n : Int) := if 0 ≤ n then n else -n
def turn (w : Warp) (p : P) : P :=
  let j := ay w p-w.seam
  ⟨ax w p-ab j,j⟩
def undo (w : Warp) (p : P) : P :=
  let x := p.x+ab p.y
  let y := p.y+w.seam
  ⟨w.e.x*x-w.e.y*y,w.e.x*y+w.e.y*x⟩

theorem turn_undo {w : Warp} (hw : w.unit = true) (p : P) : turn w (undo w p) = p := by
  simp only [Warp.unit,decide_eq_true_eq] at hw
  rcases hw with e|e|e|e <;> ext <;> simp [turn,undo,ax,ay,e] <;>
    unfold ab <;> (repeat' first | omega | split at *)

theorem undo_turn {w : Warp} (hw : w.unit = true) (p : P) : undo w (turn w p) = p := by
  simp only [Warp.unit,decide_eq_true_eq] at hw
  rcases hw with e|e|e|e <;> ext <;> simp [turn,undo,ax,ay,e] <;> omega

theorem vector {w : Warp} (hw : w.unit = true) (e : P)
    (hx : -1 ≤ e.x ∧ e.x ≤ 1) (hy : -1 ≤ e.y ∧ e.y ≤ 1) :
    (-1 ≤ ax w e ∧ ax w e ≤ 1) ∧ (-1 ≤ ay w e ∧ ay w e ≤ 1) := by
  simp only [Warp.unit,decide_eq_true_eq] at hw
  rcases hw with h|h|h|h <;> simp [ax,ay,h] <;> omega

theorem turn_add (w : Warp) (p e : P) :
    turn w (add p e) =
      ⟨(turn w p).x + ax w e + ab (turn w p).y - ab ((turn w p).y+ay w e),
       (turn w p).y+ay w e⟩ := by
  ext <;> simp only [turn,ax,ay,add,Int.mul_add] <;> grind

def standard : Grid := ⟨⟨2,0⟩,⟨0,1⟩⟩
theorem grid_ok : Region.valid standard.chart = true := by decide
theorem whereIs (q : P) : standard.tile q = (q.x/2,q.y) := by
  simp [standard,Grid.tile,Grid.chart,det,ix,iy,sub,Chart.d]

theorem stride (q : P) (a b : Int) :
    standard.slide q a b = ⟨q.x+2*a,q.y+b⟩ := by
  rw [slide_xy]
  ext <;> simp only [standard,add,scale] <;> omega

theorem neighbors {w : Warp} (hw : w.unit = true) (p e : P)
    (hx : -1 ≤ e.x ∧ e.x ≤ 1) (hy : -1 ≤ e.y ∧ e.y ≤ 1) :
    Near (standard.tile (turn w p)).1 (standard.tile (turn w (add p e))).1 ∧
    Near (standard.tile (turn w p)).2 (standard.tile (turn w (add p e))).2 := by
  obtain ⟨a,b⟩ := vector hw e hx hy
  simp only [whereIs,turn_add,Near,ab]
  repeat' first | omega | split at *

def Side (x y : Int) := (x < 0 ↔ y < 0) ∧ (0 < x ↔ 0 < y)

theorem absOffset {x y t : Int} (eq : Side x y) (ht : -1 ≤ t ∧ t ≤ 1) :
    ab (x+t) - ab x = ab (y+t) - ab y := by
  unfold Side at eq
  unfold ab
  repeat' first | omega | split at *

def central : Road → Bool
  | .gap l c e (.gap z d _ (.last r)) =>
    decide (l < 0 ∧ z = 0 ∧ 0 < r ∧ 2 ≤ e ∧ c-l+e ≤ 0 ∧ 1 ≤ d)
  | _ => false

theorem positive {r d f : Int} (hr : 0 < r) (hd : 1 ≤ d) (hf : 2 ≤ f)
    (k j : Int) : Side j ((Road.gap 0 d f (.last r)).fold k j) := by
  have e := Int.emod_nonneg (j-d) (by omega : r ≠ 0)
  simp only [fold,speed,Int.mul_zero,Int.add_zero,Int.sub_zero,Side]
  repeat' first | omega | split at *

theorem preserves {r : Road} (h : central r = true) (ok : r.ok 2 = true)
    (k j : Int) (hk : 0 ≤ k) : Side j (r.fold k j) := by
  cases r with
  | last => contradiction
  | gap l c e tail =>
    cases tail with
    | last => contradiction
    | gap z d f tl =>
      cases tl with
      | gap => contradiction
      | last a =>
        simp only [central,decide_eq_true_eq] at h
        obtain ⟨hl,rfl,ha,he,cl,hd⟩ := h
        simp only [Road.ok,Bool.and_eq_true,decide_eq_true_eq] at ok
        have hf : 2 ≤ f := ok.2.1.1.2.1
        have pos := positive ha hd hf k j
        have le := Int.mul_nonpos_of_nonneg_of_nonpos hk (show l ≤ 0 by omega)
        rw [fold]
        simp only [speed,Int.mul_zero,Int.add_zero]
        split
        · next ej =>
          unfold Side
          omega
        split
        · have := Int.emod_lt_of_pos (j-k*l-c) (show 0 < 0-l by omega)
          unfold Side
          omega
        · exact pos

end Region.Bend
