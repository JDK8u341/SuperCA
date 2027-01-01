-- Geometry shared by the file reader and the certificate verifier.
-- Two trees can have unrelated depths, origins, tilings and node ids.
import QuadBinary
set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace SuperCA.Quad
open Space

structure Box where
  x : Int
  y : Int
  right : Int
  bottom : Int
  deriving Repr

def Box.Has (e : Box) (x y : Int) := e.x ≤ x ∧ x < e.right ∧ e.y ≤ y ∧ y < e.bottom
instance (e : Box) (x y : Int) : Decidable (e.Has x y) := by unfold Box.Has; infer_instance
def Box.contains (a b : Box) : Bool :=
  decide (a.x ≤ b.x ∧ b.right ≤ a.right ∧ a.y ≤ b.y ∧ b.bottom ≤ a.bottom)
def Box.inter (a b : Box) : Box :=
  ⟨max a.x b.x,max a.y b.y,min a.right b.right,min a.bottom b.bottom⟩
def Box.void (e : Box) := decide (e.right ≤ e.x ∨ e.bottom ≤ e.y)
theorem Box.both {a b : Box} {x y : Int} (u : a.Has x y) (v : b.Has x y) :
    (a.inter b).Has x y := by
  simp only [Has,inter] at *
  omega

def Root.terminal (s : Root) := s.d == 0 || s.key == 0
namespace Dag
variable (D : Dag)

def box (s : Root) : Box := ⟨s.x,s.y,s.x+D.w s.d,s.y+D.w s.d⟩

def part (s : Root) (i j : Bool) : Root :=
  let k := s.d-1
  ⟨k,(D.kids k s.key).get i j,s.x+shift (D.w k) i,s.y+shift (D.w k) j⟩

theorem world_inside {s : Root} {x y : Int} (h : (D.box s).Has x y) :
    D.world s x y = D.paint s.d s.key (x-s.x).toNat (y-s.y).toNat := by
  unfold world plane
  split
  · rfl
  · contradiction

theorem world_out {s : Root} {x y : Int} (h : ¬(D.box s).Has x y) :
    D.world s x y = false := by
  unfold world plane
  split
  · contradiction
  · rfl

theorem world_empty {s : Root} (h : s.key=0) (x y : Int) : D.world s x y = false := by
  unfold world
  rw [h,paint_zero]
  simp [plane,black]

theorem terminal_bits {s : Root} {x y : Int} (hs : s.terminal = true)
    (h : (D.box s).Has x y) :
    D.world s x y = bits D.pitch (D.tile s.key) (x-s.x).toNat (y-s.y).toNat := by
  simp only [Root.terminal,Bool.or_eq_true,beq_iff_eq] at hs
  rcases hs with e | e
  · rw [D.world_inside h,e,D.paint_base]
  · rw [D.world_empty e,e]
    simp [bits,tile]

theorem child_exists {s : Root} {x y : Int} (pos : 0<s.d) (h : (D.box s).Has x y) :
    ∃ i j, (D.box (D.part s i j)).Has x y ∧ D.world s x y = D.world (D.part s i j) x y := by
  let k := s.d-1
  let a := (x-s.x).toNat
  let c := (y-s.y).toNat
  let i := decide (D.w k ≤ a)
  let j := decide (D.w k ≤ c)
  have d : s.d=k+1 := by unfold k; omega
  have e := h
  simp only [Box.Has,box,d,w_succ] at e
  have ix : a = shift (D.w k) i + (if a < D.w k then a else a-D.w k) ∧
      shift (D.w k) i ≤ a ∧ a < shift (D.w k) i + D.w k := by
    simp only [i,shift,decide_eq_true_eq]
    unfold a
    split <;> split <;> omega
  have iy : c = shift (D.w k) j + (if c < D.w k then c else c-D.w k) ∧
      shift (D.w k) j ≤ c ∧ c < shift (D.w k) j + D.w k := by
    simp only [j,shift,decide_eq_true_eq]
    unfold c
    split <;> split <;> omega
  have ea : a=(x-s.x).toNat := rfl
  have ec : c=(y-s.y).toNat := rfl
  have inside : (D.box (D.part s i j)).Has x y := by
    change s.x+shift (D.w k) i ≤ x ∧ x < s.x+shift (D.w k) i+D.w k ∧
      s.y+shift (D.w k) j ≤ y ∧ y < s.y+shift (D.w k) j+D.w k
    omega
  refine ⟨i,j,inside,?_⟩
  rw [D.world_inside h,D.world_inside inside,d,D.paint_succ]
  simp only [join,get_map]
  change D.paint k ((D.kids k s.key).get i j)
    (if a < D.w k then a else a-D.w k) (if c < D.w k then c else c-D.w k) = _
  change _ = D.paint k ((D.kids k s.key).get i j)
    (x-(s.x+shift (D.w k) i)).toNat (y-(s.y+shift (D.w k) j)).toNat
  congr 1 <;> omega

-- For the common case of one file contained in a larger embedding
-- this check stops at the root. Only a straddling leaf needs a scan.
def fitsBox (e : Box) : Nat → Root → Bool
  | 0, s =>
    s.key == 0 || e.contains (D.box s) ||
    (s.d == 0 && checkAll (fun j =>
      checkAll (fun i => !bits D.pitch (D.tile s.key) i j ||
        decide (e.Has (s.x+i) (s.y+j))) D.side) D.side)
  | n+1, s =>
    s.key == 0 || e.contains (D.box s) ||
    (decide (0<s.d) && four fun i j => fitsBox e n (D.part s i j))

theorem fitsBox_sound {e : Box} {n : Nat} {s : Root} (h : D.fitsBox e n s = true)
    (x y : Int) (off : ¬ e.Has x y) : D.world s x y = false := by
  by_cases inside : (D.box s).Has x y
  · induction n generalizing s with
    | zero =>
      simp only [fitsBox,Bool.or_eq_true,beq_iff_eq,Box.contains,decide_eq_true_eq,
        Bool.and_eq_true,checkAll_iff,Bool.not_eq_true'] at h
      rcases h with (empty|sub) | ⟨zero,cells⟩
      · exact D.world_empty empty x y
      · unfold Box.Has at *
        omega
      · have e0 := inside
        simp only [Box.Has,box,zero,w,width] at e0
        have cell := cells (y-s.y).toNat (by omega) (x-s.x).toNat (by omega)
        rw [D.terminal_bits (by simp [Root.terminal,zero]) inside]
        rcases cell with z|z
        · exact z
        · rw [show s.x+((x-s.x).toNat:Int) = x by omega,show s.y+((y-s.y).toNat:Int) = y by omega] at z
          contradiction
    | succ n ih =>
      simp only [fitsBox,Bool.or_eq_true,beq_iff_eq,Box.contains,decide_eq_true_eq,
        Bool.and_eq_true,four_iff] at h
      rcases h with (empty|sub) | ⟨pos,parts⟩
      · exact D.world_empty empty x y
      · unfold Box.Has at *
        omega
      · obtain ⟨i,j,inside',eq⟩ := D.child_exists pos inside
        exact eq.trans (ih (parts i j) inside')
  · exact D.world_out inside

end Dag
end SuperCA.Quad
