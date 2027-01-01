import Verified
import Skew
set_option autoImplicit false
set_option maxHeartbeats 3000000
open Region Space

namespace FactoryBand
def source := include_str "../examples/p90-rake-factory.txt"
def initial := cells source
def scr := include_str "../certificates/p90-rake-factory.scb"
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
    472614398501303446892423234099506892 := by
  have h : Band.count initial model (2^64-1) = 472614398501303446892423234099506892 := by native_decide
  rw [← h]
  exact exactPop _

#print axioms FactoryBand.everyCell
#print axioms FactoryBand.atMax
end FactoryBand

theorem sameWorld (t : Nat) :
    query Factory.initial Factory.model t = Band.query (live FactoryBand.initial) FactoryBand.model t :=
  (Factory.everyCell t).symm.trans (FactoryBand.everyCell t)
theorem samePopulation (t : Nat) :
    count Factory.initial Factory.model t = Band.count FactoryBand.initial FactoryBand.model t :=
  population_unique (Factory.exactPop t) (FactoryBand.exactPop t)
#print axioms sameWorld
#print axioms samePopulation
