import LongStart
import BlockCells
set_option autoImplicit false
open Region Space
namespace LongCase

theorem segment4 : run (live checkpoint3) 32256 = live checkpoint4 := by
  apply Blocks.connected
  native_decide

#print axioms segment4
end LongCase
