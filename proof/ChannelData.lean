import BendInput
set_option autoImplicit false
namespace Channel
open Region Space

-- This checkpoint is also the output of the independent prefix replay.
def root := pairList (include_str "long/channel-25400.xy")
def raw := include_str "../certificates/channel.scw"
def model := Bend.program raw

theorem parses : (Bend.readSCW raw).isSome = true := by native_decide
theorem shape : model.start = 25400 ∧ model.period = 12700 ∧
    model.coef 0 = ⟨142940,164879,63500⟩ := by native_decide
theorem forecast (xs : List P) : Family.count xs model (2^64-1) =
    66984717897822541072936789446989131 := by
  rw [Family.count,ite_eq_right (by rw [shape.1]; decide)]
  native_decide
end Channel
