-- Use the same search horizon for two unrelated clocks. No hints are
-- supplied to the search. Equality includes every phase of the prefix.
import GeoCases
import GeoPool
set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace GeoFound
open Region Space SuperCA.Geometric GeoCases

def Agrees (xs : Pic) (n : Nat) (v : Model) : Prop :=
  ∃ w, Search.solve xs n = some w ∧ Sound xs w ∧
    ∀ t : Nat, load xs w 255 t = load xs v 255 t

theorem agree {xs : Pic} {n : Nat} {v : Model} (ok : Sound xs v)
    (found : (Search.solve xs n).isSome = true) : Agrees xs n v := by
  obtain ⟨w,h⟩ := Option.isSome_iff_exists.mp found
  have valid := Search.solved h
  refine ⟨w,h,valid,fun t => ?_⟩
  have a := load_sound valid 255 t
  have b := load_sound ok 255 t
  exact Prod.ext (a.1.symm.trans b.1) (population_unique a.2 b.2)

theorem first : Agrees First.initial 5000 First.model := by
  apply agree First.valid
  native_decide

theorem second : Agrees Second.initial 5000 Second.model := by
  apply agree Second.valid
  native_decide

#print axioms GeoFound.agree
#print axioms GeoFound.first
#print axioms GeoFound.second
end GeoFound
