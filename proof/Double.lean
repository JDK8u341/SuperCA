import LongTail
import Segment1
import Segment2
import Segment3
import Segment4
set_option autoImplicit false
open Region Space
namespace LongCase

theorem verified : Band.Checked (live seed) model := by
  refine ⟨checkpoint4,?_,verifiedTail⟩
  rw [start]
  have h := join_runs (join_runs segment1 segment2) (join_runs segment3 segment4)
  rw [show 32256+32256+(32256+32256) = 129024 by decide,checkpoint0] at h
  exact h

theorem everyCell (t : Nat) :
    run (live seed) t = Band.query (live seed) model t := Band.allBoards verified t

theorem exactPop (t : Nat) :
    Population (run (live seed) t) (Band.count seed model t) :=
  Band.allPopulations verified t

theorem atMax : Population (run (live seed) (2^64-1))
    810437869453857481331231791724850 := by
  rw [← forecast]
  exact exactPop _

theorem everyCycle (k : Nat) :
    Population (run (live seed) (129024+k*32256)) (101080+37657*k+4956*choose2 k) := by
  have h := ((Band.allQuadratic verified 0 (by rw [period]; decide)).2 k).1
  rw [start,period,phaseZero,Nat.zero_add] at h
  exact h

#print axioms everyCell
#print axioms atMax
#print axioms everyCycle
end LongCase
