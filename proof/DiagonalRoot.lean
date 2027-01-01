import BlockCells
import Chunks
set_option autoImplicit false
namespace Diagonal
open Region Space

def seed := cells (include_str "../examples/diagonal.txt")
def checkpoint := pairList (include_str "long/diagonal-56448.xy")
theorem reached : run (live seed) 56448 = live checkpoint := by
  apply Blocks.connected
  native_decide

#print axioms reached
end Diagonal
