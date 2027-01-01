import BlockRule
set_option autoImplicit false
set_option maxHeartbeats 1800000
namespace Region.Blocks
open Space Streams Std

def address (p : P) : P := ⟨p.x/2,p.y/2⟩
def le (p q : P) := decide (¬Streams.LT q p)
def keys (xs : List P) := (distinct (xs.map address)).mergeSort le

theorem ordered (xs : List P) : (keys xs).Pairwise Streams.LT := by
  have h₁ (p q r : P) (h : le p q = true) (g : le q r = true) : le p r = true := by
    simp only [le,decide_eq_true_eq] at *
    unfold Streams.LT at *
    omega
  have h₂ (p q : P) : (le p q || le q p) = true := by
    simp only [le,Bool.or_eq_true,decide_eq_true_eq]
    unfold Streams.LT
    omega
  have h := List.pairwise_mergeSort h₁ h₂ (distinct (xs.map address))
  have nd : (keys xs).Nodup :=
    (List.mergeSort_perm _ le).symm.nodup (distinctND (xs.map address))
  apply (h.and (List.nodup_iff_pairwise_ne.mp nd)).imp
  intro a b v
  have e := of_decide_eq_true v.1
  by_cases g : Streams.LT a b
  · exact g
  exact False.elim (v.2 (tie g e))

def init (xs : List P) : Row :=
  let table := HashMap.unitOfList xs
  let b := fun x y => table.contains (P.mk x y)
  (keys xs).map fun p => item p (pack b (2*p.x) (2*p.y))

theorem init_ordered (xs : List P) : Sorted (init xs) := by
  simp only [init,Sorted,List.pairwise_map]
  exact ordered xs

theorem get_present {a : Item} {xs : Row} (s : Sorted xs) (ha : a ∈ xs) :
    get xs a.pos = a.value := by
  induction xs with
  | nil => contradiction
  | cons b xs ih =>
    rw [sorted_cons] at s
    rw [get_cons]
    rcases List.mem_cons.mp ha with rfl|mem
    · rw [ite_eq_left rfl]
    rw [ite_eq_right (Ne.symm (apart (s.1 a mem))),ih s.2 mem]

theorem get_absent {p : P} {xs : Row} (h : ∀ a ∈ xs, p ≠ a.pos) : get xs p = 0 := by
  induction xs with
  | nil => rfl
  | cons b xs ih =>
    rw [get_cons,ite_eq_right (h _ (by simp))]
    exact ih (fun a ha => h a (by simp [ha]))

theorem init_correct (xs : List P) : showAt (init xs) = live xs := by
  let table := HashMap.unitOfList xs
  let b := fun x y => table.contains (P.mk x y)
  have eq : b = live xs := by
    funext x y
    rw [Bool.eq_iff_iff]
    simp only [b,table,live,HashMap.contains_iff_mem,HashMap.mem_unitOfList]
  funext x y
  let p := address ⟨x,y⟩
  change test (get (init xs) p) (x%2) (y%2) = _
  by_cases mem : p ∈ keys xs
  · have hx : item p (pack b (2*p.x) (2*p.y)) ∈ init xs :=
      List.mem_map.mpr ⟨p,mem,rfl⟩
    have ht : get (init xs) p = pack b (2*p.x) (2*p.y) := get_present (init_ordered _) hx
    rw [ht,unpack _ _ _ _ _ (by omega) (by omega),eq]
    simp only [p,address]
    congr 1 <;> omega
  · have absent : ∀ a ∈ init xs, p ≠ a.pos := by
      intro a ha
      obtain ⟨q,hq,rfl⟩ := List.mem_map.mp ha
      exact fun h => mem (show p ∈ keys xs from (show p = q from h).symm ▸ hq)
    rw [get_absent absent,test_zero]
    symm
    rw [Bool.eq_false_iff]
    intro h
    have h := (live_spec xs ⟨x,y⟩).mp h
    apply mem
    rw [keys,List.mem_mergeSort,mem_distinct]
    exact List.mem_map.mpr ⟨_,h,rfl⟩

-- World coordinates are recovered by adding the cumulative shift (n,n).
def decode (xs : Row) (n : Nat) : Board :=
  fun x y => showAt xs (x-n) (y-n)

theorem follow {xs : Row} (h : Sorted xs) (n : Nat) :
    decode (next xs) (n+1) = step (decode xs n) := by
  funext x y
  simp only [decode,(next_spec h).2,step,Int.natCast_add,Int.natCast_one]
  congr 1 <;> congr 1 <;> omega

def walk (xs : Row) : Nat → Row
  | 0 => xs
  | n+1 => walk (next xs) n

theorem walk_spec {xs : Row} (h : Sorted xs) (t n : Nat) :
    Sorted (walk xs n) ∧ decode (walk xs n) (t+n) = run (decode xs t) n := by
  induction n generalizing xs t with
  | zero => exact ⟨h,rfl⟩
  | succ n ih =>
    obtain ⟨nd,eq⟩ := ih (next_spec h).1 (t+1)
    have aux (b : Board) : run (step b) n = run b (n+1) := by
      clear ih eq nd
      induction n with
      | zero => rfl
      | succ k hk => exact congrArg step hk
    rw [walk,show t+n.succ=t+1+n by omega,eq,follow h,aux]
    exact ⟨nd,rfl⟩

theorem walked (xs : List P) (t : Nat) :
    Sorted (walk (init xs) t) ∧ decode (walk (init xs) t) t = run (live xs) t := by
  have h := walk_spec (init_ordered xs) 0 t
  rw [Nat.zero_add,show decode (init xs) 0 = live xs by funext x y; simp [decode,init_correct]] at h
  exact h

#print axioms Region.Blocks.walked
end Region.Blocks
