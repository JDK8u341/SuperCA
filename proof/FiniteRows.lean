-- Alternative finite evaluation of the very same per-phase certificates.
-- Membership depends only on the set, and the three coefficients are
-- uniquely determined by the exact populations at cycles 0, 1 and 2.
import Extensions
import BlockCells
set_option autoImplicit false
set_option maxHeartbeats 1400000
namespace Region.Fast
open Space Std Family Family.Scheme

def bandDraw (m : Band.Model) (b : Board) (n : Nat) : Board :=
  fun x y =>
    let q := Band.basePoint m n ⟨x,y⟩
    b q.x q.y

instance : Scheme Band.Model where
  ok := Band.Model.ok
  draw := bandDraw
  total := Band.total
  subsetTest := Band.subsetTest
  counts := @Band.counts
  subset_sound := @Band.subset_sound
  propagate := by
    intro m h p hp f initial t
    exact Band.induction_all (f := f) h hp initial t

def fromBand (w : Band.Spec) : Family.Spec Band.Model :=
  ⟨w.model,w.start,w.weights⟩

theorem band_tail (w : Band.Spec) (root : List P) :
    Family.verifyTail (fromBand w) root = Band.verifyTail w root := by
  have h (xs : List P) (ws : List Poly) :
      Family.sweep w.model (distinct root) xs ws = Band.sweep w.model (distinct root) xs ws := by
    induction ws generalizing xs with
    | nil => rfl
    | cons a ws ih =>
      rw [Family.sweep,Band.sweep,ih]
      rfl
  simp only [fromBand,Family.verifyTail,Band.verifyTail,h]
  rfl

class Complete (M : Type) [Scheme M] where
  incl {m : M} (h : ok m = true) (xs ys : List P) (n : Nat)
    (eq : live xs = draw m (live ys) n) : subsetTest m n xs ys = true

instance : Complete Band.Model where
  incl := by
    intro m _ xs ys n eq
    change Band.subsetTest m n xs ys = true
    simp only [Band.subsetTest,List.all_eq_true,HashMap.contains_iff_mem,HashMap.mem_unitOfList,
      List.contains_iff_mem]
    intro p hp
    have u := (live_spec xs p).mpr hp
    rw [eq] at u
    exact (live_spec ys (Band.basePoint m n p)).mp u

instance : Complete Bend.Scheme where
  incl := by
    intro m h xs ys n eq
    change m.ok = true at h
    have good := Bend.flat_ok h
    rw [Bend.Scheme.ok,Bool.and_eq_true,Bool.and_eq_true] at h
    change Band.subsetTest m.flat n (Bend.straight m.warp xs) (Bend.straight m.warp ys) = true
    apply Complete.incl (m := m.flat) good
    funext x y
    rw [Bend.straightCell h.1.1 _ ⟨x,y⟩,eq]
    change Bend.draw m (live ys) n _ _ = bandDraw m.flat _ n x y
    simp only [Bend.draw,Bend.refPoint,Bend.turn_undo h.1.1,bandDraw]
    exact (Bend.straightCell h.1.1 ys (Band.basePoint m.flat n ⟨x,y⟩)).symm

instance : Complete Fork.Scheme where
  incl := by
    intro m h xs ys n eq
    change Fork.subsetTest m n xs ys = true
    simp only [Fork.subsetTest,List.all_eq_true,Option.any_eq_true,HashMap.contains_iff_mem,
      HashMap.mem_unitOfList,List.contains_iff_mem]
    intro p hp
    have u := (live_spec xs p).mpr hp
    rw [eq] at u
    exact (Fork.mem_expand (Fork.good h) ys n p).mp
      ((Fork.draw_spec (Fork.good h) ys n p).mp u)

instance : Complete Extension where
  incl := by
    intro m h xs ys n eq
    cases m with
    | bent c => exact Complete.incl (m := c) h xs ys n eq
    | fork c => exact Complete.incl (m := c) h xs ys n eq

theorem poly_ext {x y : Poly} (eq : ∀ n, x.eval n = y.eval n) : x = y := by
  obtain ⟨a,b,c⟩ := x
  obtain ⟨d,e,f⟩ := y
  have u := eq 0
  have v := eq 1
  have w := eq 2
  simp [Poly.eval,choose2] at u v w
  congr 1 <;> omega

variable {M : Type} [Scheme M]

theorem total_eq {m : M} (hm : ok m = true) {xs ys : List P}
    (nd : xs.Nodup) (nd' : ys.Nodup) (h : live xs = live ys) :
    Scheme.total m xs = Scheme.total m ys := by
  apply poly_ext
  intro n
  have a := Scheme.counts hm nd n
  rw [h] at a
  exact population_unique a (Scheme.counts hm nd' n)

theorem size_eq {xs ys : List P} (nd : xs.Nodup) (nd' : ys.Nodup)
    (h : live xs = live ys) : xs.length = ys.length := by
  have a : Population (live xs) xs.length := ⟨_,nd,rfl,live_spec _⟩
  rw [h] at a
  exact population_unique a ⟨_,nd',rfl,live_spec _⟩

variable [Complete M]

theorem transfer {m : M} (hm : ok m = true) {xs ys : List P}
    (nd : xs.Nodup) (nd' : ys.Nodup) (h : live xs = live ys) (a : Poly)
    (v : Family.validRow m xs a = true) : Family.validRow m ys a = true := by
  simp only [Family.validRow,Bool.and_eq_true,beq_iff_eq] at v ⊢
  rw [← total_eq hm nd nd' h,← size_eq nd nd' h]
  refine ⟨v.1,Complete.incl hm _ _ _ ?_⟩
  rw [← h]
  apply Scheme.subset_sound hm nd _ v.2
  rw [v.1.1.2]
  simpa [Poly.eval,choose2] using v.1.2

theorem last {m : M} (hm : ok m = true) {xs ys root : List P}
    (nd : xs.Nodup) (nd' : ys.Nodup) (h : live xs = live ys)
    (v : Family.endTest m root xs = true) : Family.endTest m root ys = true := by
  simp only [Family.endTest,Bool.and_eq_true,beq_iff_eq] at v ⊢
  rw [← size_eq nd nd' h]
  exact ⟨v.1,Complete.incl hm _ _ _ (h.symm.trans (Scheme.subset_sound hm nd v.1 v.2))⟩

end Region.Fast
