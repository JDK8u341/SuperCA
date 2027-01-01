import ReplayProof
import DiagonalData
set_option autoImplicit false
namespace Diagonal
open Region Space

theorem verifiedTail : Family.verifyTail model root = true := by
  apply Fast.checked_rows
  native_decide
#print axioms verifiedTail
end Diagonal
