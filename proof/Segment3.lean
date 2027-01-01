import LongStart
import BlockCells
set_option autoImplicit false
open Region Space
namespace LongCase

theorem segment3 : run (live checkpoint2) 32256 = live checkpoint3 := by
  apply Blocks.connected
  native_decide

#print axioms segment3
end LongCase
