import FiniteRows
set_option autoImplicit false
set_option maxHeartbeats 1400000
namespace Region.Fast
open Space Family
variable {M : Type} [Scheme M]

-- Both implementations run the identical row tests. Only the order of
-- the points (and the representation during the simulation) can differ.
def sweep (m : M) (root : List P) (xs : Streams.Row) (t : Nat) : List Poly → Bool
  | [] => Family.endTest m root (Blocks.extract xs t)
  | a::as => if Family.validRow m (Blocks.extract xs t) a then
      sweep m root (Blocks.next xs) (t+1) as else false

def tail (w : Family.Spec M) (root : List P) :=
  Scheme.ok w.model && (0 < w.period) &&
    sweep w.model (distinct root) (Blocks.init root) 0 w.weights

def replay (w : Family.Spec M) (seed : List P) :=
  tail w (Blocks.simulate seed w.start)

variable [Complete M]
theorem sweep_sound {m : M} (hm : Scheme.ok m = true) {root ys : List P}
    {xs : Streams.Row} {t : Nat} {ws : List Poly} (nd : Streams.Sorted xs)
    (nd' : ys.Nodup) (state : Blocks.decode xs t = live ys)
    (h : sweep m root xs t ws = true) : Family.sweep m root ys ws = true := by
  induction ws generalizing xs ys t with
  | nil =>
    exact last hm (Blocks.extractND nd t) nd' ((Blocks.extract_spec nd t).trans state) h
  | cons a as ih =>
    rw [sweep] at h
    split at h
    · next valid =>
      have row := transfer hm (Blocks.extractND nd t) nd'
        ((Blocks.extract_spec nd t).trans state) a valid
      rw [Family.sweep,ite_eq_left row]
      refine ih (Blocks.next_spec nd).1 (sparseND _) ?_ h
      rw [Blocks.follow nd,state,sparseCorrect _ nd']
    · contradiction

theorem tail_sound {w : Family.Spec M} {root : List P} (h : tail w root = true) :
    Family.verifyTail w root = true := by
  simp only [tail,Family.verifyTail,Bool.and_eq_true] at *
  refine ⟨h.1,sweep_sound h.1.1 (Blocks.init_ordered root) (distinctND _) ?_ h.2⟩
  rw [live_distinct]
  funext x y
  simp [Blocks.decode,Blocks.init_correct]

theorem replay_sound {w : Family.Spec M} {seed : List P} (h : replay w seed = true) :
    Family.Checked (live seed) w :=
  ⟨_,(Blocks.simCorrect _ _).symm,tail_sound h⟩

theorem band_sound {w : Band.Spec} {root : List P} (h : tail (fromBand w) root = true) :
    Band.verifyTail w root = true := by
  rw [← band_tail]
  exact tail_sound h

#print axioms Region.Fast.tail_sound
#print axioms Region.Fast.band_sound
#print axioms Region.Fast.replay_sound
end Region.Fast
