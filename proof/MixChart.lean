-- A chart can start after an arbitrary transient. At the switch, restart
-- the proof on an exactly simulated picture. Only the stationary wall and
-- the occupied faces of the chart are needed beyond this point.
import MixFence
import Export
set_option autoImplicit false
set_option maxHeartbeats 2200000
namespace SuperCA.Mix.Sheet
open Region Space Region.Output Geometric

def root (xs : Pic) (w : Region.Spec) := Blocks.simulate xs w.start
def tail (w : Region.Spec) : Region.Spec := { w with start := 0 }
def guardFor (f : Fence) : Mosaic.Guard := ⟨f.h,f.cap,0⟩

def check (f : Fence) (xs : Pic) (w : Region.Spec) :=
  f.throughout xs w.start &&
  let ys := root xs w
  Region.verify ys (tail w) &&
  Mosaic.sweep [guardFor f] w.c (simulate ys 0) w.period

variable {f : Fence} {xs : Pic} {w : Region.Spec}

theorem solved (h : check f xs w = true) :
    SuperCA.Sound (root xs w) (.chart (tail w)) := by
  simp only [check,Bool.and_eq_true] at h
  exact SuperCA.check_sound h.2.1

theorem restart {t : Nat} (ht : w.start ≤ t) :
    run (live xs) t = run (live (root xs w)) (t-w.start) := by
  rw [root,Blocks.simCorrect,← run_add,Nat.add_sub_of_le ht]

theorem confined (h : check f xs w = true) (t : Nat) : f.holds (run (live xs) t) := by
  simp only [check,Bool.and_eq_true] at h
  by_cases early : t < w.start
  · exact Fence.past h.1 early
  rw [restart (w:=w) (by omega)]
  have pos : 0 < w.period := (Region.verified h.2.1).positive
  let s := t-w.start
  have hr := Nat.mod_lt s pos
  have b := Mosaic.swept 0 w.period h.2.2 (g:=guardFor f) (by simp) _ hr
  rw [Nat.zero_add] at b
  have claim := Mosaic.bound h.2.1 rfl hr b (s/w.period)
  have eq : s%w.period+s/w.period*(tail w).period = s := by
    change s%w.period+s/w.period*w.period = s
    rw [Nat.mul_comm,Nat.mod_add_div]
  rw [eq] at claim
  intro p hp
  simpa only [Fence.inside,guardFor,Int.mul_zero,Int.add_zero] using claim p hp

def emit (xs : Pic) (t : Nat) (w : Region.Spec) : List Tile :=
  if t < w.start then sparse (Blocks.simulate xs t)
  else Export.emit (root xs w) (t-w.start) (.chart (tail w))

theorem emit_ok (h : check f xs w = true) (t : Nat) :
    Covers (emit xs t w) (run (live xs) t) := by
  unfold emit
  split
  · rw [← Blocks.simCorrect]
    exact sparse_ok (Blocks.simND _ _)
  · rw [restart (w:=w) (by omega)]
    exact Export.emit_ok (solved h) _

#print axioms SuperCA.Mix.Sheet.confined
#print axioms SuperCA.Mix.Sheet.emit_ok
end SuperCA.Mix.Sheet
