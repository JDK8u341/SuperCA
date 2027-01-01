-- Cartesian products and age-graded wedges become triangles and a
-- finite number of residual segments in the LIFE64 2 language.
import Tiles
set_option autoImplicit false
set_option maxHeartbeats 1600000
namespace Region.Output

theorem size_append (a b : List Tile) : size (a++b) = size a + size b := by
  simp only [size,List.map_append,List.sum_append]

def fringe (p a b : P) (h m : Nat) :=
  (List.range m).map fun (i : Nat) => Tile.line (add p (scale (h+i+1 : Nat) a)) b h

theorem fringe_size (p a b : P) (h m : Nat) : size (fringe p a b h m) = m*(h+1) := by
  induction m with
  | zero => simp [fringe,size]
  | succ m ih =>
    rw [fringe,List.range_succ,List.map_append,size_append,Nat.succ_mul]
    change size (fringe p a b h m) + _ = _
    rw [ih]
    simp [size,Tile.card]

theorem fringe_hit (p a b : P) (h m i j : Nat) (hi : h < i) (hm : i ≤ h+m) (hj : j ≤ h) :
    xy p a b i j ∈ cellsOf (fringe p a b h m) := by
  have mem : Tile.line (add p (scale i a)) b h ∈ fringe p a b h m := by
    refine List.mem_map.mpr ⟨i-h-1,List.mem_range.mpr (by omega),?_⟩
    rw [show h+(i-h-1)+1=i by omega]
  exact List.mem_flatMap.mpr ⟨_,mem,(line_mem _ _ _ _).mpr ⟨j,hj,rfl⟩⟩

def square (p a b : P) (h : Nat) :=
  [Tile.triangle p a b h,Tile.triangle (xy p a b h h) (scale (-1) a) (scale (-1) b) (h-1)]

theorem square_size (p a b : P) (h : Nat) (hh : 0 < h) :
    size (square p a b h) = (h+1)*(h+1) := by
  have f := twiceTri h
  have g := twiceTri (h-1)
  have e : (h+1)*(h+2)+(h-1+1)*(h-1+2)=2*((h+1)*(h+1)) := by
    rw [show h-1+1=h by omega,show h-1+2=h+1 by omega]
    grind
  simp only [size,square,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Tile.card]
  omega

theorem square_hit (p a b : P) (h i j : Nat) (hi : i ≤ h) (hj : j ≤ h) :
    xy p a b i j ∈ cellsOf (square p a b h) := by
  by_cases small : i+j ≤ h
  · exact List.mem_flatMap.mpr ⟨_,List.mem_cons_self ..,(tri_mem _ _ _ _ _).mpr ⟨i,j,small,rfl⟩⟩
  · refine List.mem_flatMap.mpr ⟨_,List.mem_cons_of_mem _ (List.mem_cons_self ..),?_⟩
    rw [tri_mem]
    refine ⟨h-i,h-j,by omega,?_⟩
    rw [Int.natCast_sub hi,Int.natCast_sub hj]
    ext <;> simp only [xy,add,scale] <;> grind

def segment (p a : P) (n : Nat) := if n = 0 then Tile.point p else .line p a n

theorem segment_size (p a : P) (n : Nat) : size [segment p a n] = n+1 := by
  unfold segment
  split
  · subst n; rfl
  · simp [size,Tile.card]

theorem segment_hit (p a : P) (n i : Nat) (hi : i ≤ n) :
    add p (scale i a) ∈ cellsOf [segment p a n] := by
  unfold segment
  split
  · have e : i = 0 := by omega
    simp [cellsOf,Tile.points,e,add,scale]
  · exact List.mem_flatMap.mpr ⟨_,List.mem_cons_self ..,(line_mem _ _ _ _).mpr ⟨i,hi,rfl⟩⟩

def rectangle (p a b : P) (x y : Nat) :=
  let h := min x y
  if x = 0 then [segment p b y]
  else if y = 0 then [segment p a x]
  else square p a b h ++ fringe p a b h (x-h) ++ fringe p b a h (y-h)

theorem rectangle_size (p a b : P) (x y : Nat) :
    size (rectangle p a b x y) = (x+1)*(y+1) := by
  simp only [rectangle]
  split
  · subst x; simp [segment_size]
  split
  · subst y; simp [segment_size]
  rw [size_append,size_append,fringe_size,fringe_size,square_size _ _ _ _ (by omega)]
  by_cases h : x ≤ y
  · rw [Nat.min_eq_left h,Nat.sub_self,Nat.zero_mul,Nat.add_zero,← Nat.add_mul,
      show x+1+(y-x)=y+1 by omega,Nat.mul_comm]
  · rw [Nat.min_eq_right (by omega : y ≤ x),Nat.sub_self,Nat.zero_mul,Nat.add_zero,
      ← Nat.add_mul,show y+1+(x-y)=x+1 by omega]

theorem rectangle_hit (p a b : P) (x y i j : Nat) (hi : i ≤ x) (hj : j ≤ y) :
    xy p a b i j ∈ cellsOf (rectangle p a b x y) := by
  simp only [rectangle]
  split
  · have e : i = 0 := by omega
    simpa [xy,e,add,scale] using segment_hit p b y j hj
  split
  · have e : j = 0 := by omega
    simpa [xy,e,add,scale] using segment_hit p a x i hi
  simp only [cellsOf,List.flatMap_append,List.mem_append]
  by_cases big : min x y < i
  · exact .inl (.inr (fringe_hit _ _ _ _ _ _ _ big (by omega) (by omega)))
  by_cases large : min x y < j
  · have eq : xy p a b i j = xy p b a j i := by ext <;> simp [xy,add] <;> omega
    rw [eq]
    exact .inr (fringe_hit _ _ _ _ _ _ _ large (by omega) (by omega))
  exact .inl (.inl (square_hit _ _ _ _ _ _ (by omega) (by omega)))

#print axioms Region.Output.rectangle_size
#print axioms Region.Output.rectangle_hit
end Region.Output
