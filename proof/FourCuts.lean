import FourWays
import NoPeel
set_option autoImplicit false
namespace FourWays
open Region Space

theorem liveRays : Mosaic.fourTest (Mosaic.root seed model) 45 45 model.body = true := by
  native_decide

-- These four constituents cannot be peeled off one at a time, even
-- after another arbitrarily long prefix. The assertion concerns this
-- partition. It does not rule out every possible re-encoding.
theorem noFirst : Mosaic.Quartet (run (live seed) 1688) := by
  rw [← shape.1]
  exact Mosaic.quartet ok (by decide) (by decide) liveRays

#print axioms FourWays.noFirst
end FourWays
