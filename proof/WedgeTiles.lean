import Strands
set_option autoImplicit false
set_option maxHeartbeats 2100000
namespace Region.Output
open Band Band.Road

def edges (p a b : P) (h m : Nat) :=
  (List.range m).map fun i : Nat => Tile.line (add p (scale (h+i+1 : Nat) b)) (sub a b) h

def wedge (p a b : P) (h extra : Nat) := Tile.triangle p a b h :: edges p a b h extra

theorem edge_size (p a b : P) (h m : Nat) : size (edges p a b h m) = m*(h+1) := by
  induction m with
  | zero => simp [edges,size]
  | succ m ih =>
    rw [edges,List.range_succ,List.map_append,size_append,Nat.succ_mul]
    change size (edges p a b h m) + _ = _
    rw [ih]
    simp [size,Tile.card]

theorem wedge_size (p a b : P) (h extra : Nat) :
    size (wedge p a b h extra) = (h+1)*(extra+1) + choose2 (h+1) := by
  change size ([Tile.triangle p a b h] ++ edges p a b h extra) = _
  rw [size_append,edge_size]
  have h₁ := twiceTri h
  have h₂ := twiceChoose (h+1)
  simp only [size,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Tile.card]
  have link : (h+1)*(h+2) = (h+1)*(h+1)+(h+1) := by grind
  have link' : (h+1)*(extra+1) = extra*(h+1)+(h+1) := by grind
  omega

theorem wedge_hit (p a b : P) (h extra i j : Nat) (hi : i ≤ h) (hj : i+j ≤ h+extra) :
    xy p a b i j ∈ cellsOf (wedge p a b h extra) := by
  by_cases low : i+j ≤ h
  · exact List.mem_flatMap.mpr ⟨_,List.mem_cons_self ..,(tri_mem _ _ _ _ _).mpr ⟨i,j,low,rfl⟩⟩
  have mem : Tile.line (add p (scale (i+j : Nat) b)) (sub a b) h ∈ edges p a b h extra := by
    refine List.mem_map.mpr ⟨i+j-h-1,List.mem_range.mpr (by omega),?_⟩
    rw [show h+(i+j-h-1)+1=i+j by omega]
  refine List.mem_flatMap.mpr ⟨_,List.mem_cons_of_mem _ mem,(line_mem _ _ _ _).mpr ⟨i,hi,?_⟩⟩
  rw [Int.natCast_add]
  ext <;> simp only [xy,add,scale,sub] <;> grind

def graded (p a : P) (g : Grid) (s : Strand) (eps n : Nat) : List Output.Tile :=
  let h := n+eps
  let v := scale s.speed g.v
  let o := add (sub p (scale eps a)) (scale h v)
  match s with
  | .fixed _ => [.line o (sub a v) h]
  | .grows _ d m => wedge o (sub a v) (scale d g.v) h m

theorem graded_len (p a : P) (g : Grid) (s : Strand) (eps n : Nat) :
    size (graded p a g s eps n) = ((List.range (n+eps+1)).map (fun r => s.last r+1)).sum := by
  cases s with
  | fixed w =>
    have eq (r : Nat) : (Strand.fixed w).last r + 1 = 1+r*0 := by simp [Strand.last]
    rw [List.map_congr_left (fun r _ => eq r),sumRange]
    simp [graded,size,Tile.card]
  | grows w d m =>
    have eq (r : Nat) : (Strand.grows w d m).last r + 1 = m+1+r*1 := by
      simp only [Strand.last,Nat.mul_one]; omega
    rw [List.map_congr_left (fun r _ => eq r),sumRange]
    simp only [graded,wedge_size,Nat.mul_one]

theorem graded_hit (p : P) (a : Int) (g : Grid) (s : Strand) (eps n r j : Nat)
    (hr : r < n+eps+1) (hj : j ≤ s.last r) :
    g.slide p (((n:Int)-r)*a) (r*s.speed+j*s.step) ∈ cellsOf (graded p (scale a g.u) g s eps n) := by
  let h := n+eps
  let i := h-r
  let u := scale a g.u
  let v := scale s.speed g.v
  let o := add (sub p (scale eps u)) (scale h v)
  have eq : g.slide p (((n:Int)-r)*a) (r*s.speed+j*s.step) =
      xy o (sub u v) (scale s.step g.v) i j := by
    have ci : (i:Int) = n+(eps:Int)-r := by unfold i h; omega
    have ch : (h:Int) = n+(eps:Int) := by unfold h; omega
    simp only [o,v,u,xy,slide_xy,ci,ch]
    ext <;> simp only [add,scale,sub] <;> grind
  rw [eq]
  cases s with
  | fixed w =>
    have zero : j = 0 := by change j ≤ 0 at hj; omega
    refine List.mem_flatMap.mpr ⟨_,List.mem_cons_self ..,(line_mem _ _ _ _).mpr
      ⟨i,by unfold i h; omega,?_⟩⟩
    simp [xy,zero,add,scale,o,h,v,u]
  | grows w d extra =>
    change j ≤ r+extra at hj
    exact wedge_hit _ _ _ _ _ _ _ (by unfold i h; omega) (by unfold i h; omega)

#print axioms Region.Output.graded_hit
end Region.Output
