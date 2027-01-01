import Verified
set_option autoImplicit false
set_option maxHeartbeats 3000000
open Region Space

namespace Gosper
def source := include_str "../examples/breeder.txt"
def initial := cells source
def scr := include_str "../certificates/breeder.scb"
def model := Band.program scr

theorem ok : Band.accepts source scr = true := by
  rw [Band.accepts,Bool.and_eq_true]
  constructor
  · native_decide
  · apply Fast.band_verify
    native_decide
theorem valid : Band.Checked (live initial) model := Band.accepted ok
theorem everyCell (t : Nat) : run (live initial) t = Band.query (live initial) model t :=
  Band.allBoards valid t
theorem exactPop (t : Nat) : Population (run (live initial) t) (Band.count initial model t) :=
  Band.allPopulations valid t
theorem atMax : Population (run (live initial) (2^64-1))
    443075998594971973487273041770931469 := by
  have h : Band.count initial model (2^64-1) = 443075998594971973487273041770931469 := by native_decide
  rw [← h]
  exact exactPop _

#print axioms Gosper.everyCell
#print axioms Gosper.atMax
end Gosper
