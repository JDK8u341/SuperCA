import Paged
import Dimensions
import Window
set_option autoImplicit false
set_option maxHeartbeats 1600000
namespace SuperCA.RunIndex
open Region Space
abbrev Reader := Nat → Index.Frame

def prepare (xs : List P) (w : Program) (stride : Nat) : Index.Ready Reader :=
  Paged.read xs (stride+1) w

def accept (s certificate : String) (stride : Nat) : Option Reader :=
  if fastFile s certificate then
    some (prepare (cells s) ((parse certificate).getD default) stride).value
  else none

def guess (s : String) (budget : Nat) : Option Reader :=
  (Index.discover s budget).map Index.Cache.frame

def Exact (s : String) (read : Reader) : Prop :=
  ∀ t : Nat, run (live (cells s)) t = (read t).1 ∧
    Population (run (live (cells s)) t) (read t).2

theorem prepared {xs : List P} {w : Program} (ok : check xs w = true)
    (stride t : Nat) :
    run (live xs) t = (prepare xs w stride t).1 ∧
    Population (run (live xs) t) (prepare xs w stride t).2 := by
  exact Paged.correct ok (s := stride+1) (by omega) t

theorem accept_sound {s cert : String} {stride : Nat} {read : Reader}
    (h : accept s cert stride = some read) : Exact s read := by
  unfold accept at h
  split at h
  · next ok =>
    cases h
    rw [fastFile,Bool.and_eq_true] at ok
    exact fun t => prepared (fast_sound ok.2) stride t
  · contradiction

theorem guess_sound {s : String} {budget : Nat} {read : Reader}
    (h : guess s budget = some read) : Exact s read := by
  obtain ⟨d,ok,rfl⟩ := Option.map_eq_some_iff.mp h
  exact Index.discover_sound ok

theorem Exact.view {s : String} {read : Reader} (h : Exact s read)
    (t : Nat) (x y : Int) (w hgt : Nat) :
    WindowOf (window (read t).1 x y w hgt) (run (live (cells s)) t) x y w hgt := by
  rw [(h t).1]
  exact window_correct _ _ _ _ _

theorem Exact.outside {s : String} {read : Reader} (h : Exact s read) {d : Extent}
    (size : d.matches s = true) (t : Nat) (x y : Int) (off : ¬ d.inside t x y) :
    (read t).1 x y = false := by
  rw [← (h t).1]
  exact d.dead size t x y off

#print axioms SuperCA.RunIndex.Exact.outside
#print axioms SuperCA.RunIndex.Exact.view
#print axioms SuperCA.RunIndex.accept_sound
#print axioms SuperCA.RunIndex.guess_sound
end SuperCA.RunIndex
