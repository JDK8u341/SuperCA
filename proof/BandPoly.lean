import BandInverse
import Counts
set_option autoImplicit false
set_option maxHeartbeats 1800000
namespace Region.Band
open Road

theorem len_product (xs ys : List Int) :
    (product xs ys).length = xs.length*ys.length := by
  induction xs with
  | nil => simp [product]
  | cons i xs ih =>
    change ((ys.map fun j => (i,j)) ++ product xs ys).length = _
    rw [List.length_append,List.length_map,ih,List.length_cons,Nat.add_mul,Nat.one_mul]
    omega

-- Linear weights are computed by following the road once. This avoids
-- enumerating even a single fibre in the executable certificate test.
def linear (x : Int) : Road → Nat × Nat
  | last _ => (1,0)
  | gap v c e tail =>
    if x < c then (1,0)
    else if x < c+(tail.speed-v) then
      (((c+(tail.speed-v)+e-1-x)/(tail.speed-v)).toNat+1,1)
    else if x < c+(tail.speed-v)+e then (0,0)
    else linear x tail

theorem len_linear (r : Road) (x : Int) (n : Nat) :
    (r.inv n x).length = (linear x r).1 + n*(linear x r).2 := by
  induction r with
  | last v => simp [inv,linear]
  | gap v c e tail ih =>
    simp only [inv,linear]
    repeat' first | split | exact ih | simp [repeats] <;> omega

theorem sumRange (u v m : Nat) :
    ((List.range m).map (fun r : Nat => u+r*v)).sum = m*u + choose2 m * v := by
  induction m with
  | zero => simp [choose2]
  | succ m ih =>
    rw [List.range_succ,List.map_append,List.sum_append,ih,choose_succ]
    simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]
    grind

theorem len_middle (f : Plan) (n : Nat) (x y : Int) :
    (middle f n x y).length =
      (n+bump f x+1)*(linear y f.vert).1 + choose2 (n+bump f x+1)*(linear y f.vert).2 := by
  simp only [middle,List.length_flatMap,List.length_map,len_linear,sumRange]

def outerPoly (a b c d : Nat) : Poly := ⟨a*c,a*d+b*c+b*d,2*b*d⟩
def slabPoly (k u v : Nat) : Poly := ⟨k*u+choose2 k*v,u+k*v,v⟩

theorem outerCount (a b c d n : Nat) :
    (a+n*b)*(c+n*d) = (outerPoly a b c d).eval n := by
  simp only [outerPoly,Poly.eval]
  have h := twiceChoose n
  calc
    _ = a*c + (a*d+b*c)*n + n*n*b*d := by grind
    _ = _ := by rw [← h]; grind

theorem choose_sum (n k : Nat) :
    choose2 (n+k) = choose2 k + k*n + choose2 n := by
  induction n with
  | zero => simp [choose2]
  | succ n ih =>
    rw [Nat.succ_add,choose_succ,choose_succ n,ih,Nat.mul_add,Nat.mul_one]
    omega

theorem slabCount (n k u v : Nat) :
    (n+k)*u + choose2 (n+k)*v = (slabPoly k u v).eval n := by
  rw [choose_sum]
  simp only [slabPoly,Poly.eval]
  grind

def tilePoly (f : Plan) (x y : Int) : Poly :=
  if x < f.cut-2 then
    let a := linear x f.left
    let b := linear y f.vert
    outerPoly a.1 a.2 b.1 b.2
  else if x < f.cut then ⟨0,0,0⟩
  else if x < f.cut+f.a then
    let b := linear y f.vert
    slabPoly (bump f x+1) b.1 b.2
  else
    let a := linear x f.right
    ⟨a.1,a.2,0⟩

theorem tilesLen (f : Plan) (x y : Int) (n : Nat) :
    (tiles f n x y).length = (tilePoly f x y).eval n := by
  simp only [tiles,tilePoly]
  split
  · rw [len_product,len_linear,len_linear,outerCount]
  split
  · simp [Poly.eval]
  split
  · rw [len_middle,Nat.add_assoc,slabCount]
  · rw [len_product,len_linear]
    simp [Poly.eval,Nat.mul_comm]

#print axioms Region.Band.tilesLen
end Region.Band
