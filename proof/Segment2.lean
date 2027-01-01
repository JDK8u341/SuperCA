import BlockCells
import LongStart
set_option autoImplicit false
open Region Space
namespace LongCase

theorem segment2 : run (live checkpoint1) 32256 = live checkpoint2 := by
  apply Blocks.connected
  native_decide

#print axioms segment2
end LongCase
