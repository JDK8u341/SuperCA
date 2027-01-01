import Double
import PhaseDump
set_option autoImplicit false
set_option maxHeartbeats 1800000
namespace LongCase
open Region Space Region.Output SuperCA.Dump

def doc := include_str "dumps/double-switch.life"
def emitted := fromRoot band model.model checkpoint4 model.period ((2^64-1)-model.start)
theorem audited : compareDoc emitted doc = true := by native_decide
theorem fileExact : ∃ d, read doc = some d ∧ Valid d (run (live seed) (2^64-1)) := by
  have eq : run (live seed) model.start = live checkpoint4 := by
    rw [start]
    have h := join_runs (join_runs segment1 segment2) (join_runs segment3 segment4)
    rw [show 32256+32256+(32256+32256) = 129024 by decide,checkpoint0] at h
    exact h
  have early : model.start ≤ 2^64-1 := by rw [start]; decide
  exact withCover (fromBand eq verifiedTail early) audited

#print axioms fileExact
end LongCase
