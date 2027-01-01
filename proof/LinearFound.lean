-- Discover the models from the plain starting rectangles alone. Even
-- a different partition or period must give the same board and count.
import LinearCases
import LinearSearch
set_option autoImplicit false
set_option maxHeartbeats 1600000
namespace LinearFound
open Region Space SuperCA.Linear LinearCases

def Agrees (xs : List P) (s : Nat) (v : Model) : Prop :=
  ∃ w, Search.solve xs s = some w ∧ Sound xs w ∧ LinearBound (live xs) ∧
    ∀ t : Nat, load xs w 255 t = load xs v 255 t

theorem agree {xs : List P} {s : Nat} {v : Model} (ok : Sound xs v)
    (found : (Search.solve xs s).isSome = true) : Agrees xs s v := by
  obtain ⟨w,h⟩ := Option.isSome_iff_exists.mp found
  have valid := Search.solved h
  refine ⟨w,h,valid,linear valid,fun t => ?_⟩
  have a := load_sound valid 255 t
  have b := load_sound ok 255 t
  exact Prod.ext (a.1.symm.trans b.1) (population_unique a.2 b.2)

theorem single : Agrees Gun.initial 0 Gun.model := by
  apply agree Gun.valid
  native_decide

theorem multiple : Agrees Twins.initial 0 Twins.model := by
  apply agree Twins.valid
  native_decide

theorem drifting : Agrees Puffer.initial 4096 Puffer.model := by
  apply agree Puffer.valid
  native_decide

#print axioms LinearFound.agree
#print axioms LinearFound.drifting
end LinearFound
