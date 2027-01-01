import FastRow
set_option autoImplicit false
set_option maxHeartbeats 1400000
namespace Region.Fast
open Family Space
variable {M : Type} [Scheme M] [Flatten M]

def scanRows (m : M) (root : List P) (xs : Streams.Row) (t : Nat) : List Poly → Bool
  | [] => Family.endTest m root (Blocks.extract xs t)
  | a::as => if row m (Blocks.extract xs t) a then
      scanRows m root (Blocks.next xs) (t+1) as else false

def checkRows (w : Family.Spec M) (root : List P) :=
  Scheme.ok w.model && (0 < w.period) &&
    scanRows w.model (distinct root) (Blocks.init root) 0 w.weights

theorem scan_sound {m : M} (hm : Scheme.ok m = true) {root : List P}
    {xs : Streams.Row} {t : Nat} {ws : List Poly}
    (h : scanRows m root xs t ws = true) : sweep m root xs t ws = true := by
  induction ws generalizing xs t with
  | nil => exact h
  | cons a as ih =>
    rw [scanRows] at h
    split at h
    · next e =>
      rw [sweep,ite_eq_left (row_sound hm e)]
      exact ih h
    · contradiction

variable [Complete M]
theorem checked_rows {w : Family.Spec M} {root : List P}
    (h : checkRows w root = true) : Family.verifyTail w root = true := by
  apply tail_sound
  simp only [checkRows,tail,Bool.and_eq_true] at h ⊢
  exact ⟨h.1,scan_sound h.1.1 h.2⟩

theorem checked_band {w : Band.Spec} {root : List P}
    (h : checkRows (fromBand w) root = true) : Band.verifyTail w root = true := by
  rw [← band_tail]
  exact checked_rows h

def check (w : Family.Spec M) (seed : List P) :=
  checkRows w (Blocks.simulate seed w.start)

theorem checked {w : Family.Spec M} {seed : List P} (h : check w seed = true) :
    Family.Checked (live seed) w :=
  ⟨_,(Blocks.simCorrect _ _).symm,checked_rows h⟩

-- For a separately supplied starting state, proof of reachability is
-- still required. The theorem exposes that obligation explicitly.
theorem checkedFrom {w : Family.Spec M} {seed root : List P}
    (reached : run (live seed) w.start = live root) (h : checkRows w root = true) :
    Family.Checked (live seed) w :=
  ⟨_,reached,checked_rows h⟩

#print axioms Region.Fast.checked
#print axioms Region.Fast.checked_band
#print axioms Region.Fast.checkedFrom
end Region.Fast
