import BlockCells
import LongStart
set_option autoImplicit false
open Region Space
namespace LongCase

theorem segment1 : run (live checkpoint0) 32256 = live checkpoint1 := by
  apply Blocks.connected
  native_decide

#print axioms segment1
end LongCase
