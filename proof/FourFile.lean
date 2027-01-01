import FourWays
import Dump
set_option autoImplicit false
namespace FourFile
open Space Region SuperCA FourWays

def doc := include_str "dumps/four.life"
def terms := Export.emit seed (2^64-1) (.mosaic model)
theorem audited : Dump.compareDoc terms doc = true := by native_decide
theorem exact : ∃ d, Dump.read doc = some d ∧ Dump.Valid d (run (live seed) (2^64-1)) :=
  Dump.compared sound audited

#print axioms FourFile.exact
end FourFile
