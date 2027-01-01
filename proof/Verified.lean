import ReplayProof
import Unified
set_option autoImplicit false
set_option maxHeartbeats 1700000
namespace Region.Fast
open Space Family
variable {M : Type} [Scheme M] [Complete M]

theorem otherRoot {m : M} (hm : Scheme.ok m = true) {a b xs : List P}
    (na : a.Nodup) (nb : b.Nodup) (eq : live a = live b) (nx : xs.Nodup)
    (v : Family.endTest m a xs = true) : Family.endTest m b xs = true := by
  simp only [Family.endTest,Bool.and_eq_true,beq_iff_eq] at v ⊢
  rw [← total_eq hm na nb eq]
  refine ⟨v.1,Complete.incl hm _ _ _ ?_⟩
  rw [← eq]
  exact Scheme.subset_sound hm nx v.1 v.2

theorem reorder {m : M} (hm : Scheme.ok m = true) {a b xs ys : List P} {ws : List Poly}
    (na : a.Nodup) (nb : b.Nodup) (eq : live a = live b) (nx : xs.Nodup) (ny : ys.Nodup)
    (u : live xs = live ys) (h : Family.sweep m a xs ws = true) :
    Family.sweep m b ys ws = true := by
  induction ws generalizing xs ys with
  | nil => exact otherRoot hm na nb eq ny (last hm nx ny u h)
  | cons p ps ih =>
    rw [Family.sweep] at h
    split at h
    · next test =>
      rw [Family.sweep,ite_eq_left (transfer hm nx ny u p test)]
      exact ih (sparseND _) (sparseND _) (by rw [sparseCorrect _ nx,sparseCorrect _ ny,u]) h
    · contradiction

theorem checked_verify {w : Family.Spec M} {seed : List P} (h : Checked (live seed) w) :
    Family.verify seed w = true := by
  obtain ⟨root,reached,ok⟩ := h
  have eq : live (distinct root) = live (distinct (march (distinct seed) w.start)) := by
    have e := march_eq seed 0 w.start
    rw [Nat.zero_add,simulate] at e
    rw [live_distinct,live_distinct,e,simCorrect,reached]
  simp only [Family.verify,Family.verifyTail,Bool.and_eq_true] at ok ⊢
  exact ⟨ok.1,reorder ok.1.1 (distinctND _) (distinctND _) eq (distinctND _) (distinctND _) eq ok.2⟩

theorem band_verify {w : Band.Spec} {seed : List P} (h : check (fromBand w) seed = true) :
    Band.verify seed w = true := by
  rw [Band.verify,← band_tail]
  exact checked_verify (checked h)

end Region.Fast

namespace SuperCA
open Region Space

def fastCheck (xs : List P) : Program → Bool
  | .band w => Fast.check (Fast.fromBand w) xs
  | .family w => Fast.check w xs
  | other => check xs other

theorem fast_sound {xs : List P} {w : Program} (h : fastCheck xs w = true) :
    check xs w = true := by
  cases w with
  | band w => exact Fast.band_verify h
  | family w => exact Fast.checked_verify (Fast.checked h)
  | chart _ | layers _ | mosaic _ => exact h

def fastFile (s cert : String) : Bool :=
  rectangle s && (parse cert).isSome && fastCheck (cells s) ((parse cert).getD default)

theorem fast_file {s cert : String} (h : fastFile s cert = true) : verifyFile s cert = true := by
  rw [fastFile,Bool.and_eq_true] at h
  rw [verifyFile,Bool.and_eq_true]
  exact ⟨h.1,fast_sound h.2⟩

#print axioms SuperCA.fast_file
end SuperCA
