import ForkInput
set_option autoImplicit false
namespace Diagonal
open Region Space

-- This checkpoint is also the output of the independent prefix replay.
def root := pairList (include_str "long/diagonal-56448.xy")
def raw := include_str "../certificates/diagonal.scf"
def model := Fork.program raw

theorem parses : (Fork.readSCF raw).isSome = true := by native_decide
theorem shape : model.start = 56448 ∧ model.period = 14112 ∧
    model.coef 0 = ⟨274978,139052,28224⟩ := by native_decide
theorem forecast (xs : List P) : Family.count xs model (2^64-1) =
    24112979515372639314405832813478624 := by
  rw [Family.count,ite_eq_right (by rw [shape.1]; decide)]
  native_decide
end Diagonal
