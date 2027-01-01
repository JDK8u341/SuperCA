import Inside
import Transient
set_option autoImplicit false
namespace PathCases
open Space Region Region.Layer SuperCA

def close := include_str "../examples/close-glider.txt"
def one := include_str "../examples/inside-one.txt"
def cert := include_str "../certificates/close-glider.scp"
def inner := include_str "../certificates/inside-one.scp"
def alternate := inner.replace "1 1 2 1 1 0" "1 1 4 2 2 7"
def forged := inner.replace "1 1 2 1 1 0" "1 1 2 1 2 0"
def collision := "SCP9 1\n0 0 1 1 0 0 1 0 0 0\n" ++ DenseA.scr

theorem accepted : verifyFile close cert = true ∧ verifyFile one inner = true ∧
    verifyFile one alternate = true := by native_decide

theorem closeModel : Sound (cells close) ((parse cert).getD default) := file_sound accepted.1
theorem insideModel : Sound (cells one) ((parse inner).getD default) := file_sound accepted.2.1
theorem secondEncoding : Sound (cells one) ((parse alternate).getD default) := file_sound accepted.2.2

theorem wrong : verifyFile one forged = false ∧ verifyFile close inner = false ∧
    verifyFile one cert = false ∧ verifyFile Delayed.source collision = false := by native_decide

-- The two initial patterns have the same census at every future phase
-- of their accepted tails but encode different space-time diagrams.
def total (s c : String) (r : Nat) :=
  Layer.weight (cells s) (Layer.program c) r

theorem sameCounts :
    (List.range 4).all (fun r => total close cert r == total one inner r) = true ∧
    (Layer.program cert).w.start = 56 ∧ (Layer.program inner).w.start = 56 ∧
    (Layer.program cert).body.period = 4 ∧ (Layer.program inner).body.period = 4 := by
  native_decide

theorem samePopulation (t : Nat) (h : 56 ≤ t) : ∃ n,
    Population (run (live (cells close)) t) n ∧ Population (run (live (cells one)) t) n := by
  have a : Layer.accepts close cert = true := by native_decide
  have b : Layer.accepts one inner = true := by native_decide
  have left := Layer.allPopulations (Layer.accepted a) t
  have right := Layer.allPopulations (Layer.accepted b) t
  obtain ⟨same,ta,tb,pa,pb⟩ := sameCounts
  have eq := List.all_eq_true.mp same ((t-56)%4) (List.mem_range.mpr (Nat.mod_lt _ (by decide)))
  rw [beq_iff_eq,total,total] at eq
  simp only [Layer.count,ta,tb,pa,pb,ite_eq_right (by omega : ¬t < 56),eq] at left right
  exact ⟨_,left,right⟩

theorem different :
    run (live (cells close)) 56 56 54 = false ∧ run (live (cells one)) 56 56 54 = true := by
  rw [← simCorrect,← simCorrect]
  native_decide

#print axioms closeModel
#print axioms insideModel
#print axioms wrong
#print axioms samePopulation
end PathCases
