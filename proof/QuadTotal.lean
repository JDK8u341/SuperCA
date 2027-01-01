-- A total, executable recursive specification. No cycle, separability,
-- complexity hypothesis, or prior knowledge about the input is required.
import QuadLeaf
set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace SuperCA.Quad
open Space

def width (b : Nat) : Nat → Nat
  | 0 => b
  | d+1 => width b d + width b d

theorem width_eq (b d : Nat) : width b d = b * 2^d := by
  induction d with
  | zero => simp [width]
  | succ d ih => rw [width,ih,Nat.pow_succ,← Nat.mul_assoc,Nat.mul_two]

def offset (w : Nat) (u : Bool) := (w+u.toNat)/2
theorem halves (w : Nat) (u : Bool) :
    offset (w+w) u = offset w false + offset w true := by
  cases u <;> simp [offset] <;> omega

def early (cap t : Nat) := if cap<t then cap else 0

def Tile : Nat → Type
  | 0 => Nat
  | d+1 => Q (Tile d)

def emptyTile : (d : Nat) → Tile d
  | 0 => (0:Nat)
  | d+1 => Q.mkAt fun _ _ => emptyTile d

def decode (b : Nat) : (d : Nat) → Tile d → Block
  | 0, z => bits (b+b) z
  | d+1, p => join (width b d) (Q.map p (decode b d))

theorem decode_zero (b d : Nat) : decode b d (emptyTile d) = black := by
  induction d with
  | zero => funext i j; simp [decode,emptyTile,bits,black]
  | succ d ih =>
    funext i j
    simp only [decode,emptyTile,join,get_map,get_mkAt,ih,black]

def solve (b q : Nat) : (d : Nat) → Nat → Bool → Tile (d+1) → Tile d
  | 0, t, u, p => localStep b (rect (b+b) b b) (offset b u) t p
  | d+1, t, _, p =>
    let a := early (width q d) t
    Q.mkAt fun i j =>
      solve b q d (t-a) true (Q.mkAt fun k l =>
        solve b q d a false (slide p i j k l))

theorem solve_correct {b q : Nat} (hq : q+q ≤ b)
    (d t : Nat) (u : Bool) (p : Tile (d+1)) (ht : t ≤ width q d) :
    Law (width b d) (offset (width b d) u) t (decode b (d+1) p)
      (decode b d (solve b q d t u p)) := by
  induction d generalizing u t with
  | zero =>
    rw [width] at ht
    apply leaf
    · cases u <;> simp [offset,width] <;> omega
    · cases u <;> simp [offset,width] <;> omega
  | succ d ih =>
    let a := early (width q d) t
    rw [width] at ht
    have ha : a ≤ width q d ∧ a ≤ t ∧ t-a ≤ width q d := by
      unfold a early
      split <;> omega
    let src : Q (Q Block) := Q.map (α:=Q (Tile d)) p fun r => r.map (decode b d)
    let mid := fun i j => Q.mkAt fun k l =>
      decode b d (solve b q d a false (slide p i j k l))
    let dst : Q Block := Q.map (solve b q (d+1) t u p) (decode b d)
    have one : ∀ i j k l, Law (width b d) (offset (width b d) false) a
        (join (width b d) (slide src i j k l)) ((mid i j).get k l) := by
      intro i j k l
      have e := slide_map (α:=Tile d) p (decode b d) i j k l
      unfold src
      rw [e]
      simp only [mid,get_mkAt]
      exact ih a false (slide p i j k l) ha.1
    have two : ∀ i j, Law (width b d) (offset (width b d) true) (t-a)
        (join (width b d) (mid i j)) (dst.get i j) := by
      intro i j
      simp only [dst,solve,get_map,get_mkAt]
      exact ih (t-a) true (Q.mkAt fun k l => solve b q d a false (slide p i j k l)) ha.2.2
    have v := compose mid one two
    rw [Nat.add_sub_cancel' ha.2.1,← halves _ u] at v
    exact v

def nextTile (b q d t : Nat) (p : Tile d) : Tile (d+1) :=
  Q.mkAt fun i j => solve b q d t false (corner (emptyTile d) p i j)

theorem next_correct {b q d t : Nat} {p : Tile d} {B : Board} {x y : Int}
    (hq : q+q ≤ b) (ht : t ≤ width q d) (e : width b d % 2 = 0)
    (h : Exact (width b d) (decode b d p) B x y) :
    Exact (width b (d+1)) (decode b (d+1) (nextTile b q d t p))
      (run B t) (x-offset (width b d) false) (y-offset (width b d) false)
      := by
  have hq' : width q d+width q d ≤ width b d := by
    rw [width_eq,width_eq,← Nat.add_mul]
    exact Nat.mul_le_mul_right _ hq
  apply full h (by simp [offset]; omega) (by simp [offset]; omega)
  intro i j
  have v := solve_correct hq d t false (corner (emptyTile d) p i j) ht
  change Law _ _ _ (join (width b d) ((corner (emptyTile d) p i j).map (decode b d))) _ at v
  rw [corner_map,decode_zero] at v
  simp only [nextTile,get_map,get_mkAt]
  exact v

#print axioms SuperCA.Quad.solve_correct
end SuperCA.Quad
