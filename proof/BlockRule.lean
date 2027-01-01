-- One rule for all 65,536 four-by-four neighbourhoods. Each output is
-- the middle two-by-two square of the successor. Tiling origins move
-- by (1,1) at each generation so that no boundary cells are discarded.
import Weave
set_option autoImplicit false
set_option maxHeartbeats 1800000
namespace Region.Blocks
open Space Streams

def two (a b c d : Bool) : Nat := a.toNat + 2*b.toNat + 4*c.toNat + 8*d.toNat

def test (v : Nat) (x y : Int) : Bool :=
  if y = 0 then
    if x = 0 then v%2 == 1 else v/2%2 == 1
  else if x = 0 then v/4%2 == 1 else v/8%2 == 1

theorem test_mod (v : Nat) (x y : Int) : test (v%16) x y = test v x y := by
  unfold test
  split <;> split <;> rw [Bool.eq_iff_iff,beq_iff_eq,beq_iff_eq] <;> omega

theorem test_zero (x y : Int) : test 0 x y = false := by
  unfold test; split <;> split <;> decide

def pack (b : Board) (x y : Int) :=
  two (b x y) (b (x+1) y) (b x (y+1)) (b (x+1) (y+1))

theorem unpack (b : Board) (x y i j : Int)
    (hi : 0 ≤ i ∧ i < 2) (hj : 0 ≤ j ∧ j < 2) :
    test (pack b x y) i j = b (x+i) (y+j) := by
  have aux (a b c d : Bool) :
      test (two a b c d) 0 0 = a ∧ test (two a b c d) 1 0 = b ∧
      test (two a b c d) 0 1 = c ∧ test (two a b c d) 1 1 = d := by
    cases a <;> cases b <;> cases c <;> cases d <;> decide
  have h := aux (b x y) (b (x+1) y) (b x (y+1)) (b (x+1) (y+1))
  rcases (show i = 0 ∨ i = 1 by omega) with rfl|rfl <;>
    rcases (show j = 0 ∨ j = 1 by omega) with rfl|rfl <;>
    simp only [pack,Int.add_zero,h.1,h.2.1,h.2.2.1,h.2.2.2]

def quad (v : Nat) : Board := fun x y =>
  let line := if y < 2 then v%256 else v/256
  let cell := if x < 2 then line%16 else line/16
  test cell (x%2) (y%2)

def output (v : Nat) : Nat := pack (step (quad v)) 1 1

-- The table is built by applying the B3/S23 definition to every input.
-- There is no supplied table and no assumption about its contents.
def table : Array Nat := ((List.range 65536).map output).toArray

@[inline] def horizontal (a b : Nat) := a%16 + 16*(b%16)
@[inline] def vertical (a b : Nat) := table[a%256+256*(b%256)]?.getD 0

theorem slow (a b : Nat) : vertical a b = output (a%256+256*(b%256)) := by
  have h : a%256+256*(b%256) < 65536 := by omega
  simp only [vertical,table,List.getElem?_toArray,List.getElem?_map,List.getElem?_range h,
    Option.map_some,Option.getD_some]

theorem empty : vertical 0 0 = 0 := by rw [slow]; decide

def showAt (xs : Row) : Board := fun x y =>
  test (get xs ⟨x/2,y/2⟩) (x%2) (y%2)

def bits (xs : Row) (p : P) :=
  let a := horizontal (get xs p) (get xs (add p ⟨1,0⟩))
  let b := horizontal (get xs (add p ⟨0,1⟩)) (get xs (add (add p ⟨0,1⟩) ⟨1,0⟩))
  a%256+256*(b%256)

theorem local_bits (xs : Row) (p : P) (i j : Int)
    (hi : 0 ≤ i ∧ i < 4) (hj : 0 ≤ j ∧ j < 4) :
    quad (bits xs p) i j = showAt xs (2*p.x+i) (2*p.y+j) := by
  have aux (a b : Nat) : horizontal a b < 256 := by unfold horizontal; omega
  have low (a b : Nat) : horizontal a b % 16 = a%16 := by unfold horizontal; omega
  have high (a b : Nat) : horizontal a b / 16 = b%16 := by unfold horizontal; omega
  have lower (a b : Nat) : (a%256+256*(b%256))%256 = a%256 := by omega
  have upper (a b : Nat) : (a%256+256*(b%256))/256 = b%256 := by omega
  simp only [quad,bits,showAt,lower,upper]
  simp only [Nat.mod_eq_of_lt (aux _ _),
    show (2*p.x+i)%2=i%2 by omega,show (2*p.y+j)%2=j%2 by omega]
  by_cases y : j < 2 <;> by_cases x : i < 2 <;>
    simp only [x,y,↓reduceIte,low,high,test_mod,add] <;>
    congr 2 <;> ext <;> dsimp only <;> omega

theorem center (xs : Row) (p : P) (i j : Int)
    (hi : 0 ≤ i ∧ i < 2) (hj : 0 ≤ j ∧ j < 2) :
    test (output (bits xs p)) i j = step (showAt xs) (2*p.x+i+1) (2*p.y+j+1) := by
  rw [output,unpack _ _ _ _ _ hi hj]
  unfold step
  congr 1 <;> rw [local_bits _ _ _ _ (by omega) (by omega)] <;> congr 1 <;> omega

def next (xs : Row) := combine ⟨0,1⟩ vertical (combine ⟨1,0⟩ horizontal xs)

theorem next_spec {xs : Row} (h : Sorted xs) :
    Sorted (next xs) ∧ ∀ x y, showAt (next xs) x y = step (showAt xs) (x+1) (y+1) := by
  obtain ⟨hx,eq⟩ := combine_spec h ⟨1,0⟩ horizontal (by decide)
  obtain ⟨hy,val⟩ := combine_spec hx ⟨0,1⟩ vertical empty
  refine ⟨hy,?_⟩
  intro x y
  let p : P := ⟨x/2,y/2⟩
  change test (get (combine _ _ _) p) _ _ = _
  rw [val,eq,eq,slow]
  have h := center xs p (x%2) (y%2) (by omega) (by omega)
  rw [show 2*p.x+x%2=x by unfold p; dsimp; omega,
      show 2*p.y+y%2=y by unfold p; dsimp; omega] at h
  exact h

#print axioms Region.Blocks.next_spec
end Region.Blocks
