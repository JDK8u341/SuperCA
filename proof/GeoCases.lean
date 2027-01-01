-- Two inputs with different periods and different numbers of packets consumed per trip. Both use
-- exactly the same checker and recurrence theorems.
import GeoReturns
set_option autoImplicit false
set_option maxHeartbeats 2400000
namespace GeoCases
open Region Space SuperCA.Geometric

theorem instantiate {xs : List P} {w : Model} (s : Sound xs w) (t n : Nat)
    (h : population xs t w = n) : Population (run (live xs) t) n := by
  rw [← h]
  exact s.size t

namespace First
def source := include_str "../saw195-64.txt"
def cert := include_str "../saw195.scg"
def initial := cells source
def model := (parse initial cert).getD default

theorem checked : verifyFile source cert = true := by native_decide
theorem valid : Sound initial model := file_sound checked
theorem whole (t : Nat) : run (live initial) t = board initial t model := valid.full t
theorem growth : Sawtooth (live initial) := peaks valid
theorem counterexample : Ambiguous (live initial) := growth.ambiguous
theorem nonquadratic : ¬ SuperCA.Growth.Quadratic (live initial) := growth.notQuadratic

theorem values :
    model.epoch 0 = 4560 ∧ model.gain+1 = 121 ∧
    model.stride = model.gain*model.start+4560 ∧ profile model.route 0 = 195 ∧
    population initial (2^64-1) model = 554109522525848615 ∧
    population initial (2^64) model = 554109522525848658 ∧
    population initial (10^100) model =
      587004780476443154278205862635924759059926723004240457775390297510740792083465894521025804318742081 := by
  native_decide

theorem recurrence (j : Nat) :
    model.epoch (j+1) = 121*model.epoch j+4560 ∧
      Population (run (live initial) (model.epoch j)) 195 :=
  Model.recurrence valid values.2.1 values.2.2.1 values.2.2.2.1 j

theorem last64 : Population (run (live initial) (2^64-1)) 554109522525848615 :=
  instantiate valid _ _ values.2.2.2.2.1

theorem beyond : Population (run (live initial) (2^64)) 554109522525848658 :=
  instantiate valid _ _ values.2.2.2.2.2.1

theorem googol : Population (run (live initial) (10^100))
    587004780476443154278205862635924759059926723004240457775390297510740792083465894521025804318742081 :=
  instantiate valid _ _ values.2.2.2.2.2.2

#print axioms GeoCases.First.recurrence
#print axioms GeoCases.First.counterexample
#print axioms GeoCases.First.beyond
#print axioms GeoCases.First.googol
end First

namespace Second
def source := include_str "../saw201.txt"
def cert := include_str "../saw201.scg"
def initial := cells source
def model := (parse initial cert).getD default

theorem checked : verifyFile source cert = true := by native_decide
theorem valid : Sound initial model := file_sound checked
theorem whole (t : Nat) : run (live initial) t = board initial t model := valid.full t
theorem growth : Sawtooth (live initial) := peaks valid
theorem counterexample : Ambiguous (live initial) := growth.ambiguous
theorem nonquadratic : ¬ SuperCA.Growth.Quadratic (live initial) := growth.notQuadratic

theorem values :
    model.epoch 0 = 1856 ∧ model.gain+1 = 47 ∧
    model.stride = model.gain*model.start+1104 ∧ profile model.route 0 = 302 ∧
    population initial (2^64-1) model = 1665416656928591154 ∧
    population initial (2^64) model = 1665416656928591173 ∧
    population initial (10^100) model =
      166113268369450383665154489339174959217063391704933252599370867712884709381022362791895646591274779 := by
  native_decide

theorem recurrence (j : Nat) :
    model.epoch (j+1) = 47*model.epoch j+1104 ∧
      Population (run (live initial) (model.epoch j)) 302 :=
  Model.recurrence valid values.2.1 values.2.2.1 values.2.2.2.1 j

theorem last64 : Population (run (live initial) (2^64-1)) 1665416656928591154 :=
  instantiate valid _ _ values.2.2.2.2.1

theorem beyond : Population (run (live initial) (2^64)) 1665416656928591173 :=
  instantiate valid _ _ values.2.2.2.2.2.1

theorem googol : Population (run (live initial) (10^100))
    166113268369450383665154489339174959217063391704933252599370867712884709381022362791895646591274779 :=
  instantiate valid _ _ values.2.2.2.2.2.2

#print axioms GeoCases.Second.recurrence
#print axioms GeoCases.Second.counterexample
#print axioms GeoCases.Second.beyond
#print axioms GeoCases.Second.googol
end Second

end GeoCases
