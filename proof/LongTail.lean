import ReplayProof
import LongModel
set_option autoImplicit false
open Region Space
namespace LongCase

-- All 32,256 phases are recomputed. No intermediate output is trusted.
theorem verifiedTail : Band.verifyTail model checkpoint4 = true := by
  apply Fast.checked_band
  native_decide
#print axioms verifiedTail

end LongCase
