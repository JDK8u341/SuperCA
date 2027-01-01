import Unified
set_option autoImplicit false
namespace FourWays
open Space Region

def source := include_str "../examples/four-ways.txt"
def seed := cells source
def raw := include_str "../certificates/four-ways.sct"
def model := Mosaic.program raw

theorem parse_ok : Mosaic.accepts source raw = true := by native_decide
theorem ok : Mosaic.verify seed model = true := Mosaic.accepted parse_ok
theorem sound : SuperCA.Sound seed (.mosaic model) := SuperCA.check_sound ok
theorem shape : model.start = 1688 ∧ model.period = 180 ∧
    Mosaic.weight model 0 = ⟨31820,4404,360⟩ := by native_decide

theorem everyCell (t : Nat) : run (live seed) t = Mosaic.query seed model t := sound.full t
theorem everyPopulation (t : Nat) : Population (run (live seed) t) (Mosaic.count seed model t) :=
  sound.size t
theorem everyCycle (k : Nat) : Population (run (live seed) (1688+k*180))
    (31820+4404*k+360*choose2 k) := by
  have h := ((Mosaic.allQuadratic ok 0 (by rw [shape.2.1]; decide)).2 k).1
  rw [shape.1,shape.2.1,shape.2.2,Nat.zero_add] at h
  exact h

theorem atMax : Population (run (live seed) (2^64-1))
    1890457594005213787569692936398027568 := by
  have h : Mosaic.count seed model (2^64-1) =
      1890457594005213787569692936398027568 := by native_decide
  rw [← h]
  exact everyPopulation _

#print axioms everyCell
#print axioms everyCycle
#print axioms atMax
end FourWays
