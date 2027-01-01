import Unified
set_option autoImplicit false
namespace Crossed
open Space Region

def source := include_str "../examples/crossed.txt"
def seed := cells source
def raw := include_str "../certificates/crossed.sct"
def model := Mosaic.program raw

theorem parse_ok : Mosaic.accepts source raw = true := by native_decide
theorem ok : Mosaic.verify seed model = true := Mosaic.accepted parse_ok
theorem sound : SuperCA.Sound seed (.mosaic model) := SuperCA.check_sound ok
theorem shape : model.start = 1688 ∧ model.period = 180 ∧
    Mosaic.weight model 0 = ⟨23865,3303,270⟩ := by native_decide

theorem everyCell (t : Nat) : run (live seed) t = Mosaic.query seed model t := sound.full t
theorem everyPopulation (t : Nat) : Population (run (live seed) t) (Mosaic.count seed model t) :=
  sound.size t
theorem everyCycle (k : Nat) : Population (run (live seed) (1688+k*180))
    (23865+3303*k+270*choose2 k) := by
  have h := ((Mosaic.allQuadratic ok 0 (by rw [shape.2.1]; decide)).2 k).1
  rw [shape.1,shape.2.1,shape.2.2,Nat.zero_add] at h
  exact h

theorem atMax : Population (run (live seed) (2^64-1))
    1417843195503910340677269702298520676 := by
  have h : Mosaic.count seed model (2^64-1) =
      1417843195503910340677269702298520676 := by native_decide
  rw [← h]
  exact everyPopulation _

#print axioms everyCell
#print axioms everyCycle
#print axioms atMax
end Crossed
