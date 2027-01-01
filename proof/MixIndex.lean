-- Prepare separate tables so a time query never repeats verification or
-- rebuilds a chart. Restoring a transient takes at most stride block steps.
import MixFile
import GeoIndex
set_option autoImplicit false
set_option maxHeartbeats 2200000
namespace SuperCA.Mix
open Space Region Region.Layer
open Geometric (Pic)
abbrev Reader := Index.Ready (Nat → Index.Frame)

def Exact (xs : Pic) (r : Reader) := ∀ t : Nat,
  run (live xs) t = (r t).1 ∧ Population (run (live xs) t) (r t).2

def browse (d : BlockPages.Pages) (start : Nat) (c : Index.Cache) : Reader :=
  ⟨fun t => if t < start then Index.entry (BlockPages.restore d t)
    else c.frame (t-start)⟩

def prepare (xs : Pic) (stride : Nat) : Piece → Reader
  | .chart w => browse (BlockPages.build xs (stride+1) w.start) w.start
      (Index.prepare (Sheet.root xs w) (.chart (Sheet.tail w)))
  | .clock m => Geometric.load xs m stride

theorem prepared_chart {xs : Pic} {w : Region.Spec}
    (ok : SuperCA.Sound (Sheet.root xs w) (.chart (Sheet.tail w)))
    (stride : Nat) : Exact xs (prepare xs stride (.chart w)) := by
  intro t
  simp only [prepare,browse]
  split
  · next early =>
    rw [BlockPages.restored _ _ _ _ (Nat.zero_lt_succ _) (Nat.le_of_lt early)]
    simp only [Index.entry,Index.compact_correct,Blocks.simCorrect]
    refine ⟨trivial,Blocks.simulate xs t,Blocks.simND _ _,rfl,?_⟩
    rw [← Blocks.simCorrect]
    exact live_spec _
  · rw [Sheet.restart (w:=w) (by omega)]
    exact Index.correct ok _

theorem prepared {xs : Pic} {f : Fence} {p : Piece}
    (ok : p.check f xs = true) (stride : Nat) : Exact xs (prepare xs stride p) := by
  intro t
  cases p with
  | clock m =>
    rw [Piece.check,Bool.and_eq_true] at ok
    exact Geometric.load_sound (Geometric.check_sound ok.1) stride t
  | chart w => exact prepared_chart (w:=w) (Sheet.solved ok) stride t

def combine (a b : Reader) : Reader :=
  ⟨fun t =>
    let (u,n) := a t
    let (v,k) := b t
    (union u v,n+k)⟩

def load (xs : Pic) (m : Model) (stride : Nat) : Reader :=
  combine (prepare (m.high xs) stride m.upper) (prepare (m.low xs) stride m.lower)

theorem load_sound {xs : Pic} {m : Model} (ok : Sound xs m) (stride : Nat) :
    Exact xs (load xs m stride) := by
  have h := ok.accepted
  rw [Model.check,Bool.and_eq_true] at h
  intro t
  have a := prepared h.1 stride t
  have b := prepared h.2 stride t
  refine ⟨?_,Model.add ok.accepted a.2 b.2⟩
  rw [Model.split_run ok.accepted,a.1,b.1]
  rfl

#print axioms SuperCA.Mix.load_sound
end SuperCA.Mix
