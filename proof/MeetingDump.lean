-- The core contributes the ordinary chart tiles. Enumerate only the
-- finite travellers, removing duplicates in their union at the switch.
import MeetingFile
import Dump
set_option autoImplicit false
set_option maxHeartbeats 1800000
namespace SuperCA.Meeting
open Region Space Region.Layer Region.Output

def Job.tiles (x : Job) (r n : Nat) :=
  sparse (distinct (x.pieces r n)) ++ chartAt x.body x.base r n

theorem Job.Valid.tiles_ok {x : Job} (v : x.Valid) (r n : Nat) (hr : r < x.p) :
    Covers (x.tiles r n) (run (union x.initial (live x.body)) (r+n*x.p)) := by
  apply covers _ (v.count r n hr)
  rw [v.full r n hr,Job.tiles,← live_distinct (x.pieces r n)]
  exact combine (tally (sparse_ok (distinctND _)) ⟨_,distinctND _,rfl,live_spec _⟩)
    (leaf_ok (xs := x.body) rfl v.verified v.zero r n hr)

def emit (xs : List P) (t : Nat) (w : Model) : List Tile :=
  if t < w.chart.start then sparse (Blocks.simulate xs t)
  else
    let x := job xs w
    let k := t-w.chart.start
    x.tiles (k%x.p) (k/x.p)

theorem emit_ok {xs : List P} {w : Model} (ok : check xs w = true) (t : Nat) :
    Covers (emit xs t w) (run (live xs) t) := by
  unfold emit
  split
  · rw [← Blocks.simCorrect]; exact sparse_ok (Blocks.simND _ _)
  · have v := Job.checked (x := job xs w) ok
    let k := t-w.chart.start
    have out := v.tiles_ok _ (k/(job xs w).p) (Nat.mod_lt k v.hp)
    rw [← splitTime v.hp k] at out
    rw [rewind xs w t (by omega)]
    exact out

def audit (s cert doc : String) (t : Nat) : Bool :=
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
    exact ⟨d,rfl,Dump.checked (emit_ok (file_sound v).accepted t) h⟩

#print axioms SuperCA.Meeting.emit_ok
#print axioms SuperCA.Meeting.audit_sound
end SuperCA.Meeting
