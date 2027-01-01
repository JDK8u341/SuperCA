import BlockCells
import Chunks
set_option autoImplicit false
namespace Channel
open Region Space

def seed := cells (include_str "../examples/channel.txt")
def checkpoint := pairList (include_str "long/channel-25400.xy")
theorem reached : run (live seed) 25400 = live checkpoint := by
  apply Blocks.connected
  native_decide

#print axioms reached
end Channel
