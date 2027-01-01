import DiagonalRoot
import DiagonalTail
set_option autoImplicit false
namespace Diagonal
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
    24112979515372639314405832813478624 := by
  rw [← forecast seed]
  exact everyPopulation _

theorem everyCycle (n : Nat) :
    Population (run (live seed) (56448+n*14112)) (274978+139052*n+28224*choose2 n) := by
  have h := ((Family.allQuadratic verified 0 (by rw [shape.2.1]; decide)).2 n).1
  rw [shape.1,shape.2.1,shape.2.2,Nat.zero_add] at h
  exact h

#print axioms everyCell
#print axioms everyPopulation
#print axioms atMax
#print axioms everyCycle
end Diagonal
