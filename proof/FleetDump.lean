import FleetFile
import MeetingBounds
import Dump
set_option autoImplicit false
set_option maxHeartbeats 1600000
namespace SuperCA.Fleet
open Space Region Region.Layer Region.Output

def listed (n : Nat) : List Part → List P
  | [] => []
  | a::as => (a.cells.map fun q => add q (scale n a.delta)) ++ listed n as

theorem listed_eq (n : Nat) (as : List Part) : live (listed n as) = picture n as := by
  induction as with
  | nil => rfl
  | cons a as ih => rw [listed,Meeting.joined,live_map,ih,picture,part]

def emit (xs : List P) (t : Nat) (w : Model) :=
  if t < w.start then sparse (Blocks.simulate xs t)
  else
    let k := t-w.start
    sparse (distinct (listed (k/w.period) (phase (k%w.period) (groups xs w))))

theorem emit_ok {xs : List P} {w : Model} (ok : Sound xs w) (t : Nat) :
    Covers (emit xs t w) (run (live xs) t) := by
  rw [ok.full t]
  unfold emit board frame
  by_cases early : t < w.start
  · simp only [ite_eq_left early]
    exact sparse_ok (Blocks.simND _ _)
  · simp only [ite_eq_right early,← listed_eq]
    rw [← live_distinct (listed _ _)]
    exact sparse_ok (distinctND _)

def audit (s cert doc : String) (t : Nat) :=
  verifyFile s cert && Dump.compareDoc (emit (cells s) t ((parse cert).getD default)) doc

theorem audit_sound {s cert doc : String} {t : Nat} (ok : audit s cert doc t = true) :
    ∃ d, Dump.read doc = some d ∧ Dump.Valid d (run (live (cells s)) t) := by
  rw [audit,Bool.and_eq_true] at ok
  obtain ⟨v,h⟩ := ok
  unfold Dump.compareDoc at h
  cases e : Dump.read doc with
  | none => simp [e] at h
  | some d =>
    rw [e] at h
    exact ⟨d,rfl,Dump.checked (emit_ok (file_sound v) t) h⟩

#print axioms SuperCA.Fleet.emit_ok
#print axioms SuperCA.Fleet.audit_sound
end SuperCA.Fleet
