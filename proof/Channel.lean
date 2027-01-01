import ChannelRoot
import ChannelTail
set_option autoImplicit false
namespace Channel
open Region Space

theorem verified : Family.Checked (live seed) model := by
  refine ⟨root,?_,verifiedTail⟩
  rw [shape.1]
  exact reached

theorem everyCell (t : Nat) :
    run (live seed) t = Family.query (live seed) model t := Family.allBoards verified t

theorem everyPopulation (t : Nat) :
    Population (run (live seed) t) (Family.count seed model t) :=
  Family.allPopulations verified t

theorem atMax : Population (run (live seed) (2^64-1))
    66984717897822541072936789446989131 := by
  rw [← forecast seed]
  exact everyPopulation _

theorem everyCycle (n : Nat) :
    Population (run (live seed) (25400+n*12700)) (142940+164879*n+63500*choose2 n) := by
  have h := ((Family.allQuadratic verified 0 (by rw [shape.2.1]; decide)).2 n).1
  rw [shape.1,shape.2.1,shape.2.2,Nat.zero_add] at h
  exact h

#print axioms everyCell
#print axioms everyPopulation
#print axioms atMax
#print axioms everyCycle
end Channel
