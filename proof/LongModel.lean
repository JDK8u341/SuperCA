import BandInput
import LongStart
set_option autoImplicit false
open Region Space
namespace LongCase

def certificate := include_str "../certificates/double-switch.scb"
def model := Band.program certificate
theorem parses : (Band.readSCB certificate).isSome = true := by native_decide
theorem start : model.start = 129024 := by native_decide
theorem period : model.period = 32256 := by native_decide
theorem initialSize : (distinct seed).length = 64 := by native_decide
theorem checkpointSize : (distinct checkpoint4).length = 101080 := by native_decide
theorem phaseZero : model.coef 0 = ⟨101080,37657,4956⟩ := by native_decide
theorem forecast : Band.count seed model (2^64-1) =
    810437869453857481331231791724850 := by native_decide

end LongCase
