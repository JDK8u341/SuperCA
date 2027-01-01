-- Common front end for rectangles and sparse input. Try the separated
-- model before spending memory on a whole-picture history.
import MixSearch
set_option autoImplicit false
set_option maxHeartbeats 2200000
namespace SuperCA.Mix.Search
open Region Space
open Geometric (Pic)

def large (xs : Pic) (budget : Nat) : Option Read :=
  if budget ≥ 128 && 512 ≤ xs.length && xs.length ≤ 24000 then
    (Slope.solve xs budget).map fun w => (prepare xs 255 (.chart w)).value
  else none

theorem large_sound {xs : Pic} {budget : Nat} {r : Read} (ok : large xs budget = some r)
    (t : Nat) : run (live xs) t = (r t).1 ∧ Population (run (live xs) t) (r t).2 := by
  unfold large at ok
  split at ok
  · obtain ⟨w,h,rfl⟩ := Option.map_eq_some_iff.mp ok
    exact prepared_chart (w:=w) (Slope.solved h) 255 t
  · contradiction

def choose (xs : Pic) (budget : Nat) (next : Unit → Option Read) : Option Read :=
  match seek xs budget with
  | some read => some read
  | none => match large xs budget with
    | some read => some read
    | none => next ()

theorem choose_sound {xs : Pic} {budget : Nat} {r : Read} {next : Unit → Option Read}
    (rest : ∀ a, next () = some a → ∀ t, run (live xs) t = (a t).1 ∧
      Population (run (live xs) t) (a t).2)
    (ok : choose xs budget next = some r) (t : Nat) :
    run (live xs) t = (r t).1 ∧ Population (run (live xs) t) (r t).2 := by
  unfold choose at ok
  split at ok
  · next a h => cases ok; exact seek_sound h t
  · split at ok
    · next a h => cases ok; exact large_sound h t
    · exact rest r ok t

#print axioms SuperCA.Mix.Search.choose_sound
end SuperCA.Mix.Search
