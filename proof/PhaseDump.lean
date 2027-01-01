-- Reuse a previously proved prefix and cycle. Only a single phase
-- at distance r from the certified checkpoint needs to be regenerated.
import Dump
set_option autoImplicit false
set_option maxHeartbeats 1600000
namespace SuperCA.Dump
open Space Region Region.Output

theorem withCover {xs : List Tile} {b : Board} {doc : String}
    (v : Covers xs b) (h : compareDoc xs doc = true) :
    ∃ d, read doc = some d ∧ Valid d b := by
  unfold compareDoc at h
  cases e : read doc with
  | none => simp [e] at h
  | some d =>
    rw [e] at h
    exact ⟨d,rfl,checked v h⟩

def fromRoot {M : Type} (encode : M → List P → Nat → List Tile)
    (m : M) (root : List P) (period s : Nat) :=
  encode m (Blocks.simulate root (s%period)) (s/period)

theorem fromBand {b : Board} {root : List P} {w : Band.Spec} {t : Nat}
    (start : run b w.start = live root) (v : Band.verifyTail w root = true)
    (ht : w.start ≤ t) :
    Covers (fromRoot band w.model root w.period (t-w.start)) (run b t) := by
  have hv := Band.tailFacts v
  have h := band_ok hv.good (Blocks.simND root ((t-w.start)%w.period)) ((t-w.start)/w.period)
  unfold Band.decode at h
  rw [Blocks.simCorrect] at h
  have eq : run b t = run (live root) (t-w.start) := by
    rw [← start,← run_add,Nat.add_sub_of_le ht]
  rw [eq,Band.run_picture hv]
  exact h

theorem fromFamily {M : Type} [Family.Scheme M] {b : Board} {root : List P}
    {w : Family.Spec M} {t : Nat} (encode : M → List P → Nat → List Tile)
    (correct : ∀ {m : M}, Family.Scheme.ok m = true → ∀ {xs : List P}, xs.Nodup →
      ∀ n : Nat, Covers (encode m xs n) (Family.Scheme.draw m (live xs) n))
    (start : run b w.start = live root) (v : Family.verifyTail w root = true)
    (ht : w.start ≤ t) :
    Covers (fromRoot encode w.model root w.period (t-w.start)) (run b t) := by
  have hv := Family.tailFacts v
  have h := correct hv.good (Blocks.simND root ((t-w.start)%w.period)) ((t-w.start)/w.period)
  rw [Blocks.simCorrect] at h
  have eq : run b t = run (live root) (t-w.start) := by
    rw [← start,← run_add,Nat.add_sub_of_le ht]
  rw [eq,Family.run_picture hv]
  exact h

#print axioms SuperCA.Dump.fromBand
#print axioms SuperCA.Dump.fromFamily
end SuperCA.Dump
