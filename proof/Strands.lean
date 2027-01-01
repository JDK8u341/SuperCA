import Rectangles
import BandPoints
set_option autoImplicit false
set_option maxHeartbeats 1750000
namespace Region.Output
open Band Band.Road

-- One strip of an insertion road. Its phase-zero multiplicity and
-- cycle slope are determined entirely by the cuts, never by sampling.
inductive Strand where
  | fixed (speed : Int)
  | grows (speed step : Int) (bonus : Nat)
  deriving Inhabited, Repr

def Strand.speed : Strand → Int
  | .fixed v | .grows v _ _ => v
def Strand.step : Strand → Int
  | .fixed _ => 0
  | .grows _ d _ => d
def Strand.last (s : Strand) (n : Nat) : Nat :=
  match s with
  | .fixed _ => 0
  | .grows _ _ d => n+d

def Strand.positions (s : Strand) (x : Int) (n : Nat) : List Int :=
  (List.range (s.last n + 1)).map fun i : Nat => x+n*s.speed+i*s.step

def source (x : Int) : Road → Option Strand
  | last v => some (.fixed v)
  | gap v c e r =>
    let d := r.speed-v
    if x < c then some (.fixed v)
    else if x < c+d then some (.grows v d ((c+d+e-1-x)/d).toNat)
    else if x < c+d+e then none
    else source x r

theorem fixed_pos (v x : Int) (n : Nat) : (Strand.fixed v).positions x n = [x+n*v] := by
  simp [Strand.positions,Strand.last,Strand.speed,Strand.step]

theorem pos_eq (x : Int) (r : Road) (n : Nat) :
    r.inv n x = ((source x r).map (fun s => s.positions x n)).getD [] := by
  induction r with
  | last v => simp only [source,inv,Option.map_some,Option.getD_some,fixed_pos]
  | gap v c e r ih =>
    simp only [source,inv]
    split
    · simp only [Option.map_some,Option.getD_some,fixed_pos]
    split
    · rfl
    split
    · rfl
    · exact ih

theorem ps_len (s : Strand) (x : Int) (n : Nat) :
    (s.positions x n).length = s.last n+1 := by simp [Strand.positions]

theorem ps_mem {s : Strand} {x i : Int} {n : Nat} (h : i ∈ s.positions x n) :
    ∃ a : Nat, a ≤ s.last n ∧ x+n*s.speed+a*s.step = i := by
  simpa only [Strand.positions,List.mem_map,List.mem_range,Nat.lt_succ_iff] using h

-- The same box routine is used for the young front with y fixed.
def box (g : Grid) (q : P) (x y : Strand) (n : Nat) :=
  rectangle (g.slide q (n*x.speed) (n*y.speed)) (scale x.step g.u) (scale y.step g.v)
    (x.last n) (y.last n)

theorem box_size (g : Grid) (q : P) (x y : Strand) (n : Nat) :
    size (box g q x y n) =
      (product (x.positions (g.tile q).1 n) (y.positions (g.tile q).2 n)).length := by
  rw [box,rectangle_size,len_product,ps_len,ps_len]

theorem box_hit (g : Grid) (q : P) (x y : Strand) (n : Nat) (z : Band.Tile)
    (h : z ∈ product (x.positions (g.tile q).1 n) (y.positions (g.tile q).2 n)) :
    fromTile g q z ∈ cellsOf (box g q x y n) := by
  obtain ⟨i,j⟩ := z
  obtain ⟨hi,hj⟩ := (mem_product _ _ _ _).mp h
  obtain ⟨a,ha,rfl⟩ := ps_mem hi
  obtain ⟨b,hb,rfl⟩ := ps_mem hj
  unfold box
  have e : fromTile g q ((g.tile q).1+n*x.speed+a*x.step,(g.tile q).2+n*y.speed+b*y.step) =
      xy (g.slide q (n*x.speed) (n*y.speed)) (scale x.step g.u) (scale y.step g.v) a b := by
    ext <;> simp only [fromTile,slide_xy,xy,add,scale] <;> grind
  rw [e]
  exact rectangle_hit _ _ _ _ _ _ _ ha hb

-- An exact cover statement for one source. Inclusion plus the precise
-- number of emitted slots will be used to prove disjointness globally.
def Encodes (ts : List Output.Tile) (xs : List P) :=
  size ts = xs.length ∧ xs ⊆ cellsOf ts

def cart (g : Grid) (q : P) (x y : Road) (n : Nat) :=
  match source (g.tile q).1 x, source (g.tile q).2 y with
  | some u, some v => box g q u v n
  | _, _ => []

theorem cart_ok (g : Grid) (q : P) (x y : Road) (n : Nat) :
    Encodes (cart g q x y n)
      ((product (x.inv n (g.tile q).1) (y.inv n (g.tile q).2)).map (fromTile g q)) := by
  rw [cart,pos_eq,pos_eq]
  cases source (g.tile q).1 x <;> cases source (g.tile q).2 y
  · simp [Encodes,product,size]
  · simp [Encodes,product,size]
  · have e (a : List Int) : product a [] = [] := by
      apply List.eq_nil_of_length_eq_zero
      rw [len_product]; simp
    simp [Encodes,e,size]
  · rename_i a b
    simp only [Option.map_some,Option.getD_some]
    refine ⟨by rw [List.length_map,box_size],?_⟩
    intro p hp
    obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hp
    exact box_hit _ _ _ _ _ z hz

#print axioms Region.Output.cart_ok
end Region.Output
