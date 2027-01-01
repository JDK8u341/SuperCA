-- A linear census with sparse obligations. A point of positive weight
-- is already a fixed point of the cycle-zero retraction. Only the other
-- points need a membership check. The proof recovers the original test.
import FastReplay
set_option autoImplicit false
set_option maxHeartbeats 1600000
namespace Region.Fast
open Std Space

theorem fixed {m : Band.Model} (hm : m.ok = true) (p : P)
    (hp : 0 < (Band.weight m p).base) : Band.basePoint m 0 p = p := by
  have len : 0 < (Band.points m p 0).length := by
    rw [Band.points,List.length_map,Band.tilesLen]
    simpa [Band.weight,Poly.eval,choose2] using hp
  obtain ⟨z,hz⟩ := List.exists_mem_of_length_pos len
  rw [← (Band.points_spec hm _ _ _).mp hz]
  exact Band.twice hm z 0

abbrev Requests := HashMap P Unit

def clear (xs : List P) (m : Requests) : Bool :=
  match xs with
  | [] => m.isEmpty
  | p::ps => if m.isEmpty then true else clear ps (m.erase p)

theorem cleared {xs : List P} {m : Requests} (h : clear xs m = true) :
    ∀ p ∈ m, p ∈ xs := by
  induction xs generalizing m with
  | nil =>
    intro p hp
    exact False.elim (HashMap.not_mem_of_isEmpty h hp)
  | cons x xs ih =>
    intro p hp
    rw [clear] at h
    split at h
    · next e => exact False.elim (HashMap.not_mem_of_isEmpty e hp)
    by_cases e : x = p
    · simp [e]
    · exact List.mem_cons_of_mem _ (ih h p (HashMap.mem_erase.mpr ⟨by simp [e],hp⟩))

structure Report where
  coeff : Poly
  wanted : List P

@[inline] def visit (m : Band.Model) (r : Report) (p : P) : Report :=
  let a := Band.weight m p
  ⟨r.coeff.plus a,if a.base == 0 then Band.basePoint m 0 p :: r.wanted else r.wanted⟩

def scan (m : Band.Model) (xs : List P) (r : Report) := xs.foldl (visit m) r

theorem coeff_scan (m : Band.Model) (xs : List P) (r : Report) :
    (scan m xs r).coeff =
    xs.foldl (fun a p => a.plus (Band.weight m p)) r.coeff := by
  induction xs generalizing r with
  | nil => rfl
  | cons x xs ih => exact ih (visit m r x)

theorem needed (m : Band.Model) (xs : List P) (r : Report) (q : P) :
    q ∈ (scan m xs r).wanted ↔ q ∈ r.wanted ∨
      ∃ p ∈ xs, (Band.weight m p).base = 0 ∧ Band.basePoint m 0 p = q := by
  induction xs generalizing r with
  | nil => simp [scan]
  | cons x xs ih =>
    change q ∈ (scan m xs (visit m r x)).wanted ↔ _
    rw [ih]
    simp only [visit,List.mem_cons]
    split <;> simp_all only [List.mem_cons,beq_iff_eq] <;> grind

def inspect (m : Band.Model) (xs : List P) (a : Poly) :=
  let rep := scan m xs ⟨⟨0,0,0⟩,[]⟩
  (rep.coeff == a) && clear xs (HashMap.unitOfList rep.wanted)

theorem inspected {m : Band.Model} (hm : m.ok = true) {xs : List P} {a : Poly}
    (h : inspect m xs a = true) :
    Band.total m xs = a ∧ Band.subsetTest m 0 xs xs = true := by
  simp only [inspect,Bool.and_eq_true,beq_iff_eq,coeff_scan] at h
  refine ⟨h.1,?_⟩
  simp only [Band.subsetTest,List.all_eq_true,HashMap.contains_iff_mem,
    HashMap.mem_unitOfList,List.contains_iff_mem]
  intro p hp
  by_cases hit : 0 < (Band.weight m p).base
  · rwa [Int.natCast_zero,fixed hm p hit]
  · apply cleared h.2
    rw [HashMap.mem_unitOfList,List.contains_iff_mem,needed]
    exact Or.inr ⟨p,hp,by omega,rfl⟩

-- Normalize each row to a band model. No point may be dropped, including
-- a physical point that illegally enters the empty wedge.
class Flatten (M : Type) [Family.Scheme M] where
  base : M → Band.Model
  norm : M → List P → List P
  good {m : M} (h : Family.Scheme.ok m = true) : (base m).ok = true
  weight (m : M) (xs : List P) :
    Family.Scheme.total m xs = Band.total (base m) (norm m xs)
  reflect {m : M} (h : Family.Scheme.ok m = true) {xs : List P}
    (size : (norm m xs).length = xs.length)
    (test : Band.subsetTest (base m) 0 (norm m xs) (norm m xs) = true) :
    Family.Scheme.subsetTest m 0 xs xs = true

instance : Flatten Band.Model where
  base := id
  norm := fun _ => id
  good := fun h => h
  weight := fun _ _ => rfl
  reflect := by intros; assumption

instance : Flatten Bend.Scheme where
  base := Bend.Scheme.flat
  norm := fun m => Bend.straight m.warp
  good := fun h => Bend.flat_ok h
  weight := fun _ _ => rfl
  reflect := by intros; assumption

theorem retained {xs : List P} {f : P → Option P} (size : (xs.filterMap f).length = xs.length)
    (p : P) (hp : p ∈ xs) : ∃ q, f p = some q := by
  induction xs with
  | nil => contradiction
  | cons x xs ih =>
    rw [List.filterMap_cons,List.length_cons] at size
    cases e : f x with
    | none =>
      simp only [e] at size
      have := List.length_filterMap_le f xs
      omega
    | some q =>
      simp only [e,List.length_cons,Nat.succ.injEq] at size
      rcases List.mem_cons.mp hp with rfl|hp
      · exact ⟨q,e⟩
      · exact ih size hp

instance : Flatten Fork.Scheme where
  base := Fork.Scheme.flat
  norm := Fork.straight
  good := fun h => (Fork.good h).model
  weight := fun _ _ => rfl
  reflect := by
    intro m h xs size test
    have g := Fork.good h
    change Fork.subsetTest m 0 xs xs = true
    simp only [Band.subsetTest,Fork.subsetTest,List.all_eq_true,HashMap.contains_iff_mem,
      Option.any_eq_true,HashMap.mem_unitOfList,List.contains_iff_mem] at test ⊢
    intro p hp
    obtain ⟨q,hq⟩ := retained size p hp
    have mem := test q (List.mem_filterMap.mpr ⟨p,hp,hq⟩)
    rw [Fork.ref_eq g,Int.natCast_zero,hq,Option.map_some]
    exact ⟨_,rfl,(Fork.mem_straight g _ _).mp mem⟩

instance : Flatten Extension where
  base
    | .bent m => m.flat
    | .fork m => m.flat
  norm
    | .bent m => Bend.straight m.warp
    | .fork m => Fork.straight m
  good := by
    intro m h
    cases m with
    | bent c => exact Flatten.good (m := c) h
    | fork c => exact Flatten.good (m := c) h
  weight := by intro m xs; cases m <;> rfl
  reflect := by
    intro m h xs size test
    cases m with
    | bent c => exact Flatten.reflect (m := c) h (xs := xs) size test
    | fork c => exact Flatten.reflect (m := c) h (xs := xs) size test

variable {M : Type} [Family.Scheme M] [Flatten M]
open Flatten

def row (m : M) (xs : List P) (a : Poly) :=
  let ys := norm m xs
  (0 < a.second) && (a.base == xs.length) && (ys.length == xs.length) && inspect (base m) ys a

theorem row_sound {m : M} (hm : Family.Scheme.ok m = true) {xs : List P} {a : Poly}
    (h : row m xs a = true) : Family.validRow m xs a = true := by
  simp only [row,Family.validRow,Bool.and_eq_true,beq_iff_eq] at h ⊢
  obtain ⟨sum,test⟩ := inspected (Flatten.good hm) h.2
  exact ⟨⟨⟨h.1.1.1,(Flatten.weight m xs).trans sum⟩,h.1.1.2⟩,Flatten.reflect hm h.1.2 test⟩

#print axioms Region.Fast.row_sound
end Region.Fast
