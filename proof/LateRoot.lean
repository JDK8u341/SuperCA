import BlockCells
import Transient
set_option autoImplicit false
open Region Space
namespace Delayed
def late := pairList (include_str "long/late-6144.xy")
theorem toLate : run (live seed) 6144 = live late := by
  apply Blocks.connected
  native_decide
#print axioms Delayed.toLate
end Delayed
