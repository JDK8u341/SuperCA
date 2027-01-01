-- Prove that independent discovery and external hints agree on every
-- query. The two clocks need not even recover the same separating line.
import MixCases
import MixSelect
set_option autoImplicit false
set_option maxHeartbeats 2300000
namespace MixFound
open Region Space SuperCA.Mix

def Agrees (xs : List P) (n : Nat) (v : Model) : Prop :=
  ∃ w, Search.solve xs n = some w ∧ Sound xs w ∧
    ∀ t, load xs w 255 t = load xs v 255 t

theorem agree {xs : List P} {n : Nat} {v : Model} (ok : Sound xs v)
    (hit : (Search.solve xs n).isSome = true) : Agrees xs n v := by
  obtain ⟨_,h⟩ := Option.isSome_iff_exists.mp hit
  have valid := Search.solved h
  refine ⟨_,h,valid,fun t => ?_⟩
  have a := load_sound valid 255 t
  have b := load_sound ok 255 t
  exact Prod.ext (a.1.symm.trans b.1) (population_unique a.2 b.2)

theorem mixed : Agrees MixCases.initial 5000 MixCases.model := by
  apply agree MixCases.valid
  native_decide

namespace Two
def source := include_str "../examples/two-clocks.txt"
def cert := include_str "../certificates/two-clocks.scu"
def initial := cells source
def model := (parse initial cert).getD default
theorem checked : verifyFile source cert = true := by native_decide
theorem valid : Sound initial model := file_sound checked

theorem found : Agrees initial 5000 model := by
  apply agree valid
  native_decide

private theorem instantiate {xs : List P} {w : Model} (ok : Sound xs w) (t n : Nat)
    (h : population xs t w = n) : Population (run (live xs) t) n := by
  rw [← h]
  exact ok.size t

theorem beyond : Population (run (live initial) (2^64)) 2219526179454439831 := by
  apply instantiate valid
  native_decide

end Two
#print axioms MixFound.mixed
#print axioms MixFound.Two.found
#print axioms MixFound.Two.beyond
end MixFound
