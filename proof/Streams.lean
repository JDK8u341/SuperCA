-- Ordered streams of nonzero tiles. A merge is the exact pointwise
-- combination at matching addresses, with absent entries read as zero.
import Sparse
set_option autoImplicit false
set_option maxHeartbeats 1700000
namespace Region.Streams

structure Item where
  x : Int
  y : Int
  value : Nat
  deriving Inhabited,Repr,DecidableEq

abbrev Row := List Item
@[inline] def Item.pos (a : Item) : P := ⟨a.x,a.y⟩
@[inline] def item (p : P) (v : Nat) : Item := ⟨p.x,p.y,v⟩
def LT (a b : P) : Prop := a.y < b.y ∨ a.y = b.y ∧ a.x < b.x
@[inline] instance (a b : P) : Decidable (LT a b) := by unfold LT; infer_instance

theorem tr {a b c : P} (h : LT a b) (g : LT b c) : LT a c := by
  unfold LT at *
  omega

theorem apart {a b : P} (h : LT a b) : a ≠ b := by
  unfold LT at h
  intro e
  subst a
  omega

theorem tie {a b : P} (h : ¬LT a b) (g : ¬LT b a) : a = b := by
  unfold LT at *
  ext <;> omega

def After (p : P) (xs : Row) := ∀ a ∈ xs, LT p a.pos

def Sorted (xs : Row) := xs.Pairwise (fun a b => LT a.pos b.pos)

theorem sorted_cons (a : Item) (xs : Row) :
    Sorted (a::xs) ↔ After a.pos xs ∧ Sorted xs := List.pairwise_cons

theorem after_cons {a : Item} {xs : Row} {p : P} (before : LT p a.pos)
    (h : Sorted (a::xs)) : After p (a::xs) := by
  intro b hb
  rcases List.mem_cons.mp hb with rfl|hb
  · exact before
  exact tr before (((sorted_cons _ _).mp h).1 _ hb)

def get : Row → P → Nat
  | [], _ => 0
  | a::xs,p => if p = a.pos then a.value else get xs p

theorem get_cons (a : Item) (xs : Row) (p : P) :
    get (a::xs) p = if p = a.pos then a.value else get xs p := rfl

theorem get_after {xs : Row} {p : P} (h : After p xs) : get xs p = 0 := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    rw [get,ite_eq_right (apart (h a (by simp)))]
    exact ih (fun b hb => h b (by simp [hb]))

def put (p : P) (v : Nat) (xs : Row) : Row :=
  if v == 0 then xs else item p v :: xs

def merge (f : Nat → Nat → Nat) (xs ys : Row) : Row :=
  match xs,ys with
  | [],[] => []
  | a::as,[] => put a.pos (f a.value 0) (merge f as [])
  | [],b::bs => put b.pos (f 0 b.value) (merge f [] bs)
  | a::as,b::bs =>
    if LT a.pos b.pos then put a.pos (f a.value 0) (merge f as (b::bs))
    else if LT b.pos a.pos then put b.pos (f 0 b.value) (merge f (a::as) bs)
    else put a.pos (f a.value b.value) (merge f as bs)
termination_by xs.length + ys.length

theorem put_after {p q : P} {xs : Row} (v : Nat) (h : LT p q) (l : After p xs) :
    After p (put q v xs) := by
  unfold put
  split
  · exact l
  · intro a ha
    rcases List.mem_cons.mp ha with rfl|ha
    · exact h
    exact l _ ha

theorem merged_after {p : P} {xs ys : Row} (f : Nat → Nat → Nat)
    (l : After p xs) (r : After p ys) : After p (merge f xs ys) := by
  induction xs,ys using merge.induct with
  | case1 => rw [merge]; exact l
  | case2 a as ih =>
    rw [merge]
    exact put_after _ (l a (by simp)) (ih (fun b hb => l b (by simp [hb])) r)
  | case3 b bs ih =>
    rw [merge]
    exact put_after _ (r b (by simp)) (ih l (fun a ha => r a (by simp [ha])))
  | case4 a as b bs h ih =>
    rw [merge,ite_eq_left h]
    exact put_after _ (l a (by simp)) (ih (fun c hc => l c (by simp [hc])) r)
  | case5 a as b bs h g ih =>
    rw [merge,ite_eq_right h,ite_eq_left g]
    exact put_after _ (r b (by simp)) (ih l (fun c hc => r c (by simp [hc])))
  | case6 a as b bs h g ih =>
    rw [merge,ite_eq_right h,ite_eq_right g]
    exact put_after _ (l a (by simp)) (ih (fun c hc => l c (by simp [hc]))
      (fun c hc => r c (by simp [hc])))

structure Law (f : Nat → Nat → Nat) (xs ys zs : Row) : Prop where
  sorted : Sorted zs
  value : ∀ p : P, get zs p = f (get xs p) (get ys p)

theorem put_sorted {p : P} {xs : Row} (v : Nat) (h : After p xs) (s : Sorted xs) :
    Sorted (put p v xs) := by
  unfold put
  split
  · exact s
  · exact (sorted_cons _ _).mpr ⟨h,s⟩

theorem get_put {p : P} {xs : Row} (v : Nat) (h : After p xs) (q : P) :
    get (put p v xs) q = if q = p then v else get xs q := by
  by_cases e : v = 0
  · subst v
    simp only [put,beq_self_eq_true,↓reduceIte]
    split
    · next eq => subst q; exact get_after h
    · rfl
  · simp only [put,beq_iff_eq,e,↓reduceIte,get]; rfl

theorem merged {xs ys : Row} (f : Nat → Nat → Nat) (zero : f 0 0 = 0)
    (l : Sorted xs) (r : Sorted ys) : Law f xs ys (merge f xs ys) := by
  induction xs,ys using merge.induct with
  | case1 =>
    rw [merge]
    exact ⟨l,fun _ => zero.symm⟩
  | case2 a as ih =>
    obtain ⟨lo,sl⟩ := (sorted_cons _ _).mp l
    have h := ih sl r
    have bound := merged_after (ys := []) f lo (by simp [After])
    rw [merge]
    refine ⟨put_sorted _ bound h.sorted,?_⟩
    intro q
    rw [get_put _ bound,h.value,get_cons a as]
    split <;> rfl
  | case3 b bs ih =>
    obtain ⟨lo,sr⟩ := (sorted_cons _ _).mp r
    have h := ih l sr
    have bound := merged_after (xs := []) f (by simp [After]) lo
    rw [merge]
    refine ⟨put_sorted _ bound h.sorted,?_⟩
    intro q
    rw [get_put _ bound,h.value]
    simp only [get]
    split <;> rfl
  | case4 a as b bs h ih =>
    obtain ⟨lo,sl⟩ := (sorted_cons _ _).mp l
    have after := after_cons h r
    have prev := ih sl r
    have bound := merged_after f lo after
    rw [merge,ite_eq_left h]
    refine ⟨put_sorted _ bound prev.sorted,?_⟩
    intro q
    rw [get_put _ bound,prev.value,get_cons a as]
    split
    · next eq => subst q; rw [get_after after]
    · rfl
  | case5 a as b bs h g ih =>
    obtain ⟨lo,sr⟩ := (sorted_cons _ _).mp r
    have after := after_cons g l
    have prev := ih l sr
    have bound := merged_after f after lo
    rw [merge,ite_eq_right h,ite_eq_left g]
    refine ⟨put_sorted _ bound prev.sorted,?_⟩
    intro q
    rw [get_put _ bound,prev.value,get_cons b bs]
    split
    · next eq => subst q; rw [get_after after]
    · rfl
  | case6 a as b bs h g ih =>
    have eq := tie h g
    obtain ⟨lo,sl⟩ := (sorted_cons _ _).mp l
    obtain ⟨hi,sr⟩ := (sorted_cons _ _).mp r
    have prev := ih sl sr
    rw [← eq] at hi
    have bound := merged_after f lo hi
    rw [merge,ite_eq_right h,ite_eq_right g]
    refine ⟨put_sorted _ bound prev.sorted,?_⟩
    intro q
    rw [get_put _ bound,prev.value,get_cons a as,get_cons b bs,eq]
    split <;> rfl

end Region.Streams
