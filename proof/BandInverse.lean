import BandTiles
set_option autoImplicit false
set_option maxHeartbeats 2200000
namespace Region.Band
open Road

theorem left_ok {r : Road} {cut : Int} (h : leftOK cut r = true) : ok 1 r = true := by
  cases r with
  | last => rfl
  | gap v c e tail =>
    cases tail with
    | gap => contradiction
    | last w =>
      simp only [leftOK,decide_eq_true_eq] at h
      rw [ok,Bool.and_eq_true,Bool.and_eq_true]
      refine ⟨⟨decide_eq_true ?_,rfl⟩,rfl⟩
      change v < w ∧ 2 ≤ e ∧ 2 + 1*v ≤ e ∧ 2 - 1*w ≤ e
      simp [Int.one_mul]
      omega

theorem left_bound {r : Road} {cut : Int} (h : leftOK cut r = true) (n : Nat) (z : Int) :
    r.fold n z < cut-2 ↔ z < cut-2 := by
  cases r with
  | last v =>
    have e : v = 0 := of_decide_eq_true h
    simp [fold,e]
  | gap v c e tail =>
    cases tail with
    | gap => contradiction
    | last w =>
      simp only [leftOK,decide_eq_true_eq] at h
      obtain ⟨hv,rfl,rfl,hc⟩ := h
      have h₁ := Int.mul_nonpos_of_nonneg_of_nonpos (Int.natCast_nonneg n) (by omega : v ≤ 0)
      have h₂ := Int.emod_lt_of_pos (z-n*v-c) (by omega : 0 < 0-v)
      simp only [fold,speed,Int.mul_zero]
      repeat' first | omega | split

theorem right_bound {f : Plan} (hf : valid f = true) (n : Nat) (z : Int) :
    f.cut+f.a ≤ f.right.fold n z ↔ f.cut+f.a*(n+1) ≤ z := by
  obtain ⟨_,hv,hs,_,h,_⟩ := facts hf
  have eq : f.cut+f.a+(n:Int)*f.right.speed = f.cut+f.a*(n+1) := by rw [hv]; grind
  rw [← eq]
  constructor
  · intro he
    by_cases q : z < f.cut+f.a+n*f.right.speed
    · rw [before hs q] at he
      omega
    · omega
  · exact begins h hs

def tiles (f : Plan) (n : Nat) (x y : Int) : List Tile :=
  if x < f.cut-2 then product (f.left.inv n x) (f.vert.inv n y)
  else if x < f.cut then []
  else if x < f.cut+f.a then middle f n x y
  else product (f.right.inv n x) [y]

theorem tilesND {f : Plan} (hf : valid f = true) (n : Nat) (x y : Int) :
    (tiles f n x y).Nodup := by
  obtain ⟨_,_,_,hl,hr,hv⟩ := facts hf
  unfold tiles
  split
  · exact productND (invND (left_ok hl) _ _) (invND hv _ _)
  split
  · simp
  split
  · exact middleND hf _ _ _
  · exact productND (invND hr _ _) (by simp)

theorem left_case {f : Plan} (hf : valid f = true) (n : Nat) (i j : Int)
    (hi : i < f.cut-2) (x y : Int) :
    (i,j) ∈ tiles f n x y ↔ fold2 f n i j = (x,y) := by
  obtain ⟨ha,_,_,hl,hr,hv⟩ := facts hf
  have low := (left_bound hl n i).mpr hi
  have bound := right_bound hf n i
  have hh := Int.mul_nonneg (by omega : 0 ≤ f.a) (by omega : 0 ≤ (n:Int)+1)
  unfold tiles
  split
  · rw [mem_product,inv_spec (left_ok hl),inv_spec hv,fold2,ite_eq_left hi,Prod.mk.injEq]
  split
  · rw [fold2,ite_eq_left hi,Prod.mk.injEq]
    simp only [List.not_mem_nil,false_iff]
    omega
  split
  · rw [mem_middle hf _ (by omega),fold2,ite_eq_left hi,Prod.mk.injEq]
    omega
  · rw [mem_product,inv_spec hr,List.mem_singleton,fold2,ite_eq_left hi,Prod.mk.injEq]
    omega

theorem middle_case {f : Plan} (hf : valid f = true) (n : Nat) (i j : Int)
    (hi : f.cut-2 ≤ i ∧ i < f.cut+f.a*(n+1)) (x y : Int) :
    (i,j) ∈ tiles f n x y ↔ fold2 f n i j = (x,y) := by
  obtain ⟨ha,_,_,hl,hr,hv⟩ := facts hf
  have low := left_bound hl n i
  have bound := right_bound hf n i
  have ⟨lo,up,_⟩ := uncolumn hf n i hi
  have out (e : fold2 f n i j = (x,y)) : f.cut ≤ x ∧ x < f.cut+f.a := by
    rw [fold2,ite_eq_right (by omega),ite_eq_left hi.2,Prod.mk.injEq] at e
    omega
  unfold tiles
  split
  · rw [mem_product,inv_spec (left_ok hl),inv_spec hv]
    exact ⟨fun _ => by omega,fun e => by have := out e; omega⟩
  split
  · simp only [List.not_mem_nil,false_iff]
    intro e; have := out e; omega
  split
  · rw [mem_middle hf _ (by omega)]
    exact ⟨fun h => h.2.2,fun e => ⟨hi.1,hi.2,e⟩⟩
  · rw [mem_product,inv_spec hr,List.mem_singleton]
    exact ⟨fun _ => by omega,fun e => by have := out e; omega⟩

theorem right_case {f : Plan} (hf : valid f = true) (n : Nat) (i j : Int)
    (hi : f.cut+f.a*(n+1) ≤ i) (x y : Int) :
    (i,j) ∈ tiles f n x y ↔ fold2 f n i j = (x,y) := by
  obtain ⟨ha,_,_,hl,hr,hv⟩ := facts hf
  have low := left_bound hl n i
  have bound := (right_bound hf n i).mpr hi
  have hh := Int.mul_nonneg (by omega : 0 ≤ f.a) (by omega : 0 ≤ (n:Int)+1)
  have eq : fold2 f n i j = (f.right.fold n i,j) := by
    rw [fold2,ite_eq_right (by omega),ite_eq_right (by omega)]
  unfold tiles
  split
  · rw [mem_product,inv_spec (left_ok hl),inv_spec hv,eq,Prod.mk.injEq]
    omega
  split
  · simp only [List.not_mem_nil,false_iff,eq,Prod.mk.injEq]
    omega
  split
  · rw [mem_middle hf _ (by omega),eq,Prod.mk.injEq]
    omega
  · rw [mem_product,inv_spec hr,List.mem_singleton,eq,Prod.mk.injEq]

theorem tiles_spec {f : Plan} (hf : valid f = true) (n : Nat) (x y i j : Int) :
    (i,j) ∈ tiles f n x y ↔ fold2 f n i j = (x,y) := by
  by_cases small : i < f.cut-2
  · exact left_case hf n i j small x y
  by_cases large : f.cut+f.a*(n+1) ≤ i
  · exact right_case hf n i j large x y
  · exact middle_case hf n i j (by omega) x y

theorem fold_normal {f : Plan} (hf : valid f = true) (n : Nat) (i j : Int) :
    let b := fold2 f n i j
    fold2 f 0 b.1 b.2 = b := by
  obtain ⟨ha,_,_,hl,hr,hv⟩ := facts hf
  dsimp only
  by_cases low : i < f.cut-2
  · have h := (left_bound hl n i).mpr low
    rw [show fold2 f n i j = (f.left.fold n i,f.vert.fold n j) by rw [fold2,ite_eq_left low]]
    simp only [fold2,ite_eq_left h,normalized (left_ok hl),normalized hv]
  by_cases high : f.cut+f.a*(n+1) ≤ i
  · have h := (right_bound hf n i).mpr high
    have e : fold2 f n i j = (f.right.fold n i,j) := by
      rw [fold2,ite_eq_right low,ite_eq_right (by omega)]
    rw [e]
    simp only [fold2,Int.zero_add,Int.mul_one]
    rw [ite_eq_right (by omega),ite_eq_right (by omega),normalized hr]
  · obtain ⟨lo,up,m,_,_,em⟩ := uncolumn hf n i (by omega)
    let q := (i-f.cut)/f.a
    let x := i-q*f.a
    have hx : f.cut ≤ x ∧ x < f.cut+f.a := ⟨lo,up⟩
    have e : fold2 f n i j = (x,f.vert.fold m j) := by
      rw [fold2,ite_eq_right low,ite_eq_left (by omega),em]
    rw [e]
    simp only [fold2,Int.zero_add,Int.mul_one]
    have zero : (x-f.cut)/f.a = 0 := by
      apply Int.le_antisymm
      · rw [Int.ediv_le_iff_le_mul (by omega),Int.zero_mul]; omega
      · rw [Int.le_ediv_iff_mul_le (by omega),Int.zero_mul]; omega
    rw [ite_eq_right (by omega),ite_eq_left hx.2]
    simp only [zero,Int.zero_mul,Int.sub_zero,normalized hv]

#print axioms Region.Band.tiles_spec
end Region.Band
