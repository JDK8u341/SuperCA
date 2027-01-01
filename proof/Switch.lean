import Verified
set_option autoImplicit false
set_option maxHeartbeats 3000000
open Region Space

namespace Switch
def source := include_str "../examples/switch-engine-breeder.txt"
def initial := cells source
def scr := include_str "../certificates/switch-engine-breeder.scb"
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
    236307199250651719244453244704799635 := by
  have h : Band.count initial model (2^64-1) = 236307199250651719244453244704799635 := by native_decide
  rw [← h]
  exact exactPop _

#print axioms Switch.everyCell
#print axioms Switch.atMax
end Switch
