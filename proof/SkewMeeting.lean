-- One cell of vertical displacement invalidates the independent
-- trajectories. The same seed is accepted by a new, finite interaction.
import MeetingCases
import Tilted
set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace SkewMeeting
open Region Space SuperCA.Meeting

def cert := include_str "../certificates/tilted-recovered.scx"
theorem replay : (parse cert).isSome = true ∧
    check Tilted.bad ((parse cert).getD default) = true := by native_decide

theorem learned : MeetingCases.solved Tilted.bad 1984 2113 11345 = true := by native_decide
theorem populationAtEncounter : Population (run (live Tilted.bad) 2113) 11345 :=
  (MeetingCases.result learned).2.2

theorem solved : ∃ w, Search.solve Tilted.bad 1984 = some w ∧ Sound Tilted.bad w :=
  (MeetingCases.result learned).1

#print axioms SkewMeeting.solved
#print axioms SkewMeeting.populationAtEncounter
end SkewMeeting
