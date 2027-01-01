import Channel
import PhaseDump
set_option autoImplicit false
set_option maxHeartbeats 1800000
namespace Channel
open Region Space Region.Output SuperCA.Dump

def doc := include_str "dumps/channel.life"
def emitted := fromRoot bent model.model root model.period ((2^64-1)-model.start)
theorem audited : compareDoc emitted doc = true := by native_decide
theorem fileExact : ∃ d, read doc = some d ∧ Valid d (run (live seed) (2^64-1)) := by
  have eq : run (live seed) model.start = live root := by
    rw [shape.1]
    exact reached
  have early : model.start ≤ 2^64-1 := by rw [shape.1]; decide
  exact withCover (fromFamily bent (@bend_ok) eq verifiedTail early) audited

#print axioms fileExact
end Channel
