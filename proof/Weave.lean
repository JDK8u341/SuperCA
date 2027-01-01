-- Tail-recursive implementation. The translated argument is read lazily
-- to avoid allocating an intermediate list of shifted addresses.
import Streams
set_option autoImplicit false
set_option maxHeartbeats 1700000
namespace Region.Streams

@[inline] def shifted (d : P) (a : Item) := item (sub a.pos d) a.value

theorem shift_sorted {xs : Row} (h : Sorted xs) (d : P) :
    Sorted (xs.map (shifted d)) := by
  rw [Sorted,List.pairwise_map]
  exact List.Pairwise.imp (by
    intro a b g
    simp only [LT,shifted,item,Item.pos,sub] at *
    omega) h

theorem get_shift (xs : Row) (d p : P) :
    get (xs.map (shifted d)) p = get xs (add p d) := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    rw [List.map_cons,get_cons,get_cons a,ih]
    have eq : p = (shifted d a).pos ↔ add p d = a.pos := by
      simp only [shifted,item,Item.pos,sub,add,P.ext_iff]
      omega
    simp only [eq]
    rfl

@[inline] def emit (x y : Int) (v : Nat) (acc : Row) : Row :=
  if v == 0 then acc else ⟨x,y,v⟩::acc

theorem emit_rev (p : P) (v : Nat) (acc tail : Row) :
    (emit p.x p.y v acc).reverse ++ tail = acc.reverse ++ put p v tail := by
  simp only [emit,put,item]
  split <;> simp

@[specialize] def weave (d : P) (f : Nat → Nat → Nat) (xs ys acc : Row) : Row :=
  match xs,ys with
  | [],[] => acc.reverse
  | a::as,[] => weave d f as [] (emit a.x a.y (f a.value 0) acc)
  | [],b::bs => weave d f [] bs (emit (b.x-d.x) (b.y-d.y) (f 0 b.value) acc)
  | a::as,b::bs =>
    if LT a.pos (shifted d b).pos then weave d f as (b::bs) (emit a.x a.y (f a.value 0) acc)
    else if LT (shifted d b).pos a.pos then
      weave d f (a::as) bs (emit (b.x-d.x) (b.y-d.y) (f 0 b.value) acc)
    else weave d f as bs (emit a.x a.y (f a.value b.value) acc)
termination_by xs.length + ys.length

theorem weave_correct (d : P) (f : Nat → Nat → Nat) (xs ys acc : Row) :
    weave d f xs ys acc = acc.reverse ++ merge f xs (ys.map (shifted d)) := by
  induction xs,ys,acc using weave.induct d f with
  | case1 acc => simp [weave,merge]
  | case2 acc a as ih =>
    rw [List.map_nil,merge,weave,ih]
    exact emit_rev a.pos _ _ _
  | case3 acc b bs ih =>
    rw [List.map_cons,merge,weave,ih]
    exact emit_rev (shifted d b).pos _ _ _
  | case4 acc a as b bs h ih =>
    rw [List.map_cons,merge,ite_eq_left h,weave,ite_eq_left h,ih,List.map_cons]
    exact emit_rev a.pos _ _ _
  | case5 acc a as b bs h g ih =>
    rw [List.map_cons,merge,ite_eq_right h,ite_eq_left g,weave,ite_eq_right h,ite_eq_left g,ih]
    exact emit_rev (shifted d b).pos _ _ _
  | case6 acc a as b bs h g ih =>
    rw [List.map_cons,merge,ite_eq_right h,ite_eq_right g,weave,ite_eq_right h,ite_eq_right g,ih]
    exact emit_rev a.pos _ _ _

@[inline] def combine (d : P) (f : Nat → Nat → Nat) (xs : Row) : Row :=
  weave d f xs xs []

theorem combine_spec {xs : Row} (l : Sorted xs) (d : P) (f : Nat → Nat → Nat) (zero : f 0 0 = 0) :
    Sorted (combine d f xs) ∧ ∀ p : P, get (combine d f xs) p = f (get xs p) (get xs (add p d)) := by
  have m := merged f zero l (shift_sorted l d)
  simp only [combine,weave_correct,List.reverse_nil,List.nil_append]
  exact ⟨m.sorted,fun p => (m.value p).trans (by rw [get_shift])⟩

#print axioms Region.Streams.combine_spec
end Region.Streams
