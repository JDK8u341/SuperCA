import Arms
set_option autoImplicit false
set_option maxHeartbeats 1600000
namespace Inside
open Space Region Region.Layer Std

def table := HashMap.unitOfList bodyCells

def flood (d : P) : Nat → List P
  | 0 => [spine d 6]
  | t+1 => distinct (((flood d t).flatMap near).filter fun q =>
      table.contains q && follow d q)

theorem Joined.reaches {n : Nat} {h : P} {A : P → Prop} (j : Joined n h A)
    (mid : A middle) {d : P} (hd : d ∈ axis) {t : Nat} {q : P}
    (hq : q ∈ flood d t) : A (walk q d n) := by
  induction t generalizing q with
  | zero =>
    simp only [flood,List.mem_singleton] at hq
    exact hq.symm ▸ j.bridgeEnd mid hd
  | succ t ih =>
    simp only [flood,mem_distinct,List.mem_filter,Bool.and_eq_true,table,
      HashMap.contains_iff_mem,HashMap.mem_unitOfList,List.contains_iff_mem] at hq
    obtain ⟨support,body,next⟩ := hq
    obtain ⟨p,hp,link⟩ := List.mem_flatMap.mp support
    have live := (split n _).mpr (.inl ((same (invariant hd next n)).mpr (anchor body)))
    simp only [near,List.mem_flatMap,List.mem_map,List.mem_range] at link
    obtain ⟨i,hi,k,hk,rfl⟩ := link
    exact j.next (ih hp) live (by simp only [walk,add]; omega) (by simp only [walk,add]; omega)

def signs : List Int := [-1,1]
def across (x y : Int) : P := ⟨32+40*x,32+4*y⟩
def vertical (x y : Int) : P := ⟨32+7*x,32+45*y⟩

def checks := signs.all fun x =>
  let east := flood ⟨x,0⟩ 20
  let south := flood ⟨0,x⟩ 20
  signs.all fun y => east.contains (across x y) && south.contains (vertical y x)

theorem checked : checks = true := by native_decide

def edgeX (x y : Int) (n : Nat) := walk (across x y) ⟨x,0⟩ n
def edgeY (x y : Int) (n : Nat) := walk (vertical x y) ⟨0,y⟩ n

theorem Joined.edges {n : Nat} {h : P} {A : P → Prop} (j : Joined n h A)
    (mid : A middle) (x y : Int) (hx : x ∈ signs) (hy : y ∈ signs) :
    A (edgeX x y n) ∧ A (edgeY x y n) := by
  have ok := checked
  simp only [checks,List.all_eq_true,Bool.and_eq_true,List.contains_iff_mem] at ok
  have ex : (⟨x,0⟩ : P) ∈ axis := by
    simp [signs] at hx
    rcases hx with rfl|rfl <;> simp [axis]
  have ey : (⟨0,y⟩ : P) ∈ axis := by
    simp [signs] at hy
    rcases hy with rfl|rfl <;> simp [axis]
  exact ⟨j.reaches mid ex (ok x hx y hy).1,j.reaches mid ey (ok y hy x hx).2⟩

#print axioms Inside.Joined.edges
end Inside
