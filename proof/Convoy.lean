-- A moving assembly overlaps its previous phase. Greedy assignment of
-- those points to the stationary group fails, but the whole translation
-- is verified directly. This is a small regression for SCV12 round trips.
import FleetGrowth
set_option autoImplicit false
set_option maxHeartbeats 1800000
namespace Convoy
open Region Space Region.Layer SuperCA.Fleet

def file := include_str "../examples/convoy.txt"
def cert := include_str "../certificates/convoy.scv"
def xs := cells file
def last := Blocks.simulate xs 4
def greedy := divide (SuperCA.Index.compact last).value xs (velocities 4)

theorem overlap : (xs.any fun q => live last q.x q.y) = true ∧
    test 4 greedy = false := by native_decide

theorem accepted : verifyFile file cert = true := by native_decide
theorem learned : search xs 0 periods = some ⟨0,12⟩ := by native_decide
theorem velocity : run (live xs) 4 = shift ⟨1,1⟩ (live xs) := by
  have h : connects xs (xs.map fun p => add p ⟨1,1⟩) 4 = true := by native_decide
  rw [connected h,live_map]

theorem weight : (List.range 4).all (fun r => (simulate xs r).length == 25) = true := by
  native_decide

theorem moves (t : Nat) :
    run (live xs) t = shift (scale (t/4:Nat) ⟨1,1⟩) (run (live xs) (t%4)) := by
  rw [← period_run velocity,show t%4+t/4*4 = t by omega]

theorem populationAt (t : Nat) : Population (run (live xs) t) 25 := by
  have h := weight
  simp only [List.all_eq_true,List.mem_range,beq_iff_eq] at h
  rw [moves,← simCorrect]
  exact shift_count ⟨_,simND _ _,h _ (by omega),live_spec _⟩ _

theorem far (n : Nat) : run (live xs) (4*n) (n+1) (n:Int) = true := by
  rw [Nat.mul_comm,← Nat.zero_add (n*4),period_run velocity]
  have h : live xs 1 0 = true := by native_decide
  simpa [shift,scale,run,show (n:Int)+1-n=1 by omega] using h

#print axioms Convoy.accepted
#print axioms Convoy.moves
#print axioms Convoy.far
end Convoy
