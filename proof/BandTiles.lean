import BandGrid
import RoadFibres
set_option autoImplicit false
set_option maxHeartbeats 1800000
namespace Region.Band
open Road

abbrev Tile := Int × Int

def product (xs ys : List Int) : List Tile :=
  xs.flatMap fun i => ys.map (fun j => (i,j))

theorem mem_product (xs ys : List Int) (i j : Int) :
    (i,j) ∈ product xs ys ↔ i ∈ xs ∧ j ∈ ys := by
  simp only [product,List.mem_flatMap,List.mem_map,Prod.mk.injEq]
  constructor
  · rintro ⟨x,hx,y,hy,rfl,rfl⟩; exact ⟨hx,hy⟩
  · rintro ⟨hx,hy⟩; exact ⟨_,hx,_,hy,rfl,rfl⟩

theorem productND {xs ys : List Int} (a : xs.Nodup) (b : ys.Nodup) :
    (product xs ys).Nodup := by
  apply flatND _ a
  · intro x _
    exact mapND _ b (by simp)
  · intro x _ y _ p hp hq
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp hp
    obtain ⟨k,_,e⟩ := List.mem_map.mp hq
    exact (congrArg Prod.fst e).symm

def bump (f : Plan) (x : Int) : Nat := if f.cut+f.a-2 ≤ x then 1 else 0
def column (f : Plan) (n : Nat) (x : Int) (age : Nat) := x + ((n:Int)-age)*f.a

def middle (f : Plan) (n : Nat) (x y : Int) : List Tile :=
  (List.range (n+bump f x+1)).flatMap fun age =>
    (f.vert.inv age y).map (fun j => (column f n x age,j))

theorem columnInj {f : Plan} (hf : valid f = true) (n : Nat) (x : Int) (r s : Nat)
    (h : column f n x r = column f n x s) : r = s := by
  have ha := (facts hf).1
  unfold column at h
  have a : (((n:Int)-r)-(n-s))*f.a = 0 := by rw [Int.sub_mul]; omega
  have := (Int.mul_eq_zero.mp a).resolve_right (by omega)
  omega

theorem middleND {f : Plan} (hf : valid f = true) (n : Nat) (x y : Int) :
    (middle f n x y).Nodup := by
  apply flatND _ List.nodup_range
  · intro r _
    exact mapND _ (invND (facts hf).2.2.2.2.2 r y) (by simp)
  · intro r _ s _ z hz hz'
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp hz
    obtain ⟨k,_,e⟩ := List.mem_map.mp hz'
    exact columnInj hf n x r s (congrArg Prod.fst e).symm

theorem column_spec {f : Plan} (hf : valid f = true) (n : Nat) {x : Int}
    (hx : f.cut ≤ x ∧ x < f.cut+f.a) (r : Nat) (hr : r < n+bump f x+1) :
    let i := column f n x r
    f.cut-2 ≤ i ∧ i < f.cut+f.a*(n+1) ∧ (i-f.cut)/f.a = (n:Int)-r := by
  have ha := (facts hf).1
  have md : (x-f.cut)/f.a = 0 := by
    have hh : 0 < f.a := by omega
    apply Int.le_antisymm
    · rw [Int.ediv_le_iff_le_mul hh,Int.zero_mul]; omega
    · rw [Int.le_ediv_iff_mul_le hh,Int.zero_mul]; omega
  dsimp only [column]
  refine ⟨?_,?_,?_⟩
  · by_cases late : r ≤ n
    · have := Int.mul_nonneg (by omega : 0 ≤ (n:Int)-r) (by omega : 0 ≤ f.a)
      omega
    · unfold bump at hr
      have h : (n:Int)-r = -1 := by split at hr <;> omega
      rw [h,Int.neg_mul,Int.one_mul]
      split at hr <;> omega
  · have := Int.mul_le_mul_of_nonneg_right
      (by omega : (n:Int)-r ≤ n) (by omega : 0 ≤ f.a)
    rw [Int.mul_add,Int.mul_one,Int.mul_comm f.a]
    omega
  · rw [show x+((n:Int)-r)*f.a-f.cut = x-f.cut+((n:Int)-r)*f.a by omega,
      Int.add_mul_ediv_right _ _ (by omega),md,Int.zero_add]

theorem uncolumn {f : Plan} (hf : valid f = true) (n : Nat) (i : Int)
    (hi : f.cut-2 ≤ i ∧ i < f.cut+f.a*(n+1)) :
    let m := (i-f.cut)/f.a
    let x := i-m*f.a
    f.cut ≤ x ∧ x < f.cut+f.a ∧
    ∃ r : Nat, r < n+bump f x+1 ∧ column f n x r = i ∧ (r:Int) = n-m := by
  have ha : 0 < f.a := by have := (facts hf).1; omega
  have hh := (facts hf).1
  let m := (i-f.cut)/f.a
  have ml : -1 ≤ m := by
    rw [show m = (i-f.cut)/f.a by rfl,Int.le_ediv_iff_mul_le ha,Int.neg_mul,Int.one_mul]
    omega
  have mu : m ≤ n := by
    rw [show m = (i-f.cut)/f.a by rfl,Int.ediv_le_iff_le_mul ha]
    rw [Int.mul_add,Int.mul_one,Int.mul_comm f.a] at hi
    omega
  have lo : m*f.a ≤ i-f.cut := Int.ediv_mul_le _ (by omega)
  have hi' : i-f.cut < m*f.a+f.a := by
    have h := Int.lt_ediv_add_one_mul_self (i-f.cut) ha
    rw [Int.add_mul,Int.one_mul] at h
    exact h
  change f.cut ≤ i-m*f.a ∧ i-m*f.a < f.cut+f.a ∧
    ∃ r : Nat, r < n+bump f (i-m*f.a)+1 ∧ column f n (i-m*f.a) r = i ∧ (r:Int) = n-m
  refine ⟨by omega,by omega,((n:Int)-m).toNat,?_,?_,by omega⟩
  · by_cases hneg : m = -1
    · rw [hneg,Int.neg_mul,Int.one_mul]
      unfold bump
      split <;> omega
    · omega
  · unfold column
    rw [show (n:Int)-(((n:Int)-m).toNat:Int) = m by omega]
    omega

theorem mem_middle {f : Plan} (hf : valid f = true) (n : Nat) {x : Int}
    (hx : f.cut ≤ x ∧ x < f.cut+f.a) (y i j : Int) :
    (i,j) ∈ middle f n x y ↔
    f.cut-2 ≤ i ∧ i < f.cut+f.a*(n+1) ∧ fold2 f n i j = (x,y) := by
  have hv := (facts hf).2.2.2.2.2
  constructor
  · intro h
    obtain ⟨r,hr,hr'⟩ := List.mem_flatMap.mp h
    obtain ⟨k,hk,e⟩ := List.mem_map.mp hr'
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
    obtain ⟨lo,hi,eq⟩ := column_spec hf n hx _ (List.mem_range.mp hr)
    refine ⟨lo,hi,?_⟩
    rw [fold2,ite_eq_right (by omega),ite_eq_left hi]
    dsimp only
    rw [eq,show (n:Int)-(n-r) = r by omega,(inv_spec hv r y k).mp hk]
    unfold column
    simp
  · rintro ⟨lo,hi,eq⟩
    rw [fold2,ite_eq_right (by omega),ite_eq_left hi] at eq
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
    obtain ⟨_,_,r,hr,e,er⟩ := uncolumn hf n i ⟨lo,hi⟩
    refine List.mem_flatMap.mpr ⟨r,List.mem_range.mpr hr,List.mem_map.mpr ⟨j,?_,?_⟩⟩
    · rw [inv_spec hv,er]
    · rw [e]

end Region.Band
