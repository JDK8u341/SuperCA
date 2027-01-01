import Transient
import Outside
set_option autoImplicit false
set_option maxHeartbeats 1500000
open Region Region.Layer Space
namespace Delayed

-- Reach of the Moore rule, with no rectangular boundary condition.
theorem light (t : Nat) (x y : Int) (h : x < -(t:Int)) : run main t x y = false := by
  induction t generalizing x y with
  | zero =>
    have init : DenseA.initial.all (fun q => decide (0 ≤ q.x)) = true := by native_decide
    rw [run,main,Bool.eq_false_iff]
    intro alive
    have := List.all_eq_true.mp init ⟨x,y⟩ ((live_spec _ ⟨x,y⟩).mp alive)
    simp only [decide_eq_true_eq] at this
    omega
  | succ t ih =>
    rw [run]
    apply step_empty (p := ⟨x,y⟩)
    intro i j hi _
    apply ih
    simp only
    omega

theorem separated (k t : Nat) (h : t+4 ≤ 2*k) :
    Separated ⟨-1,0⟩ (fixedBlock k) (run main t) := by
  intro p q hp hq
  have bound : -(t:Int) ≤ q.x := by
    apply Classical.byContradiction
    intro e
    rw [light t q.x q.y (by omega)] at hq
    contradiction
  have hpx : p.x+2*(k:Int) ≤ 1 := by
    have a : sub p (offset k) ∈ block := (live_spec _ (sub p (offset k))).mp hp
    simp only [block,List.mem_cons,List.not_mem_nil,or_false,P.ext_iff,sub,offset] at a
    omega
  simp [proj,one]
  omega

theorem aLongMatch (k t : Nat) (h : t+4 ≤ 2*k) : actual k t = predicted k t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    change step (actual k t) = union (fixedBlock k) (step (run main t))
    rw [ih (by omega),predicted,step_union (separated k t (by omega)),stable]

theorem gridShape : DenseA.model.c = FourMovers.axisChart := by native_decide
theorem startTime : DenseA.model.start = 56 := by native_decide
theorem periodTime : DenseA.model.period = 4 := by native_decide

-- The left portion of the expanding body contains translated copies
-- of the same local collision, with an arbitrary delay of 4*k.
theorem parallel (k t : Nat) (ht : 56 ≤ t) (x y : Int) (hx : x ≤ 3) :
    run main (t+4*k) (x-2*k) y = run main t x y := by
  unfold main
  rw [DenseA.everyCell,DenseA.everyCell]
  simp only [Region.query,startTime,ite_eq_right (show ¬ t < 56 by omega),
    ite_eq_right (show ¬ t+4*k < 56 by omega),tailFrame,frame,worldKey,relative,
    periodTime,gridShape,show t+4*k-56=t-56+k*4 by omega,
    Nat.add_mul_mod_self_right,Nat.add_mul_div_right _ _ (show 0<4 by decide)]
  congr 1
  simp [FourMovers.axisChart,key,ix,iy,Chart.pad,Chart.d,sub,add,scale,det,
    idx,cap,move,Key.ext_iff,P.ext_iff]
  repeat' first | omega | constructor | split at *

theorem patch (k t : Nat) (ht : 56 ≤ t) (x y : Int) (hx : x ≤ 3) :
    predicted k (t+4*k) (x-2*k) y = predicted 0 t x y := by
  rw [predicted,predicted,union,union,parallel k t ht x y hx]
  have e : fixedBlock k (x-2*k) y = fixedBlock 0 x y := by
    simp only [fixedBlock,shift,offset]
    congr 1
    omega
  rw [e]

theorem broken (k : Nat) :
    step (predicted k (103+4*k)) ≠ predicted k (104+4*k) := by
  have h : step (predicted k (103+4*k)) (2-2*k) 1 = step (predicted 0 103) 2 1 := by
    apply stepCongr _ _ ⟨2-2*k,1⟩ ⟨2,1⟩
    intro i j hi _
    change predicted k _ (2-2*k+i) (1+j) = predicted 0 _ (2+i) (1+j)
    rw [show (2:Int)-2*k+i=2+i-2*k by omega]
    exact patch k 103 (by decide) _ _ (by omega)
  intro eq
  rw [eq,patch k 104 (by decide) 2 1 (by decide),localBreak.1,localBreak.2] at h
  contradiction

-- Quantification over arbitrary finite supports, *not* over a fixed
-- 64x64 input box. There is no horizon test for this superposition.
theorem arbitrarilyLate (H : Nat) :
    ∃ k : Nat, (∀ t ≤ H, actual k t = predicted k t) ∧
      ∃ t : Nat, H < t ∧ actual k t ≠ predicted k t := by
  let k := H+4
  refine ⟨k,fun t ht => aLongMatch k t (by unfold k; omega),?_⟩
  by_cases e : actual k (103+4*k) = predicted k (103+4*k)
  · refine ⟨104+4*k,by unfold k; omega,?_⟩
    intro f
    apply broken k
    rw [← e,← f,show 104+4*k=103+4*k+1 by omega]
    rfl
  · exact ⟨103+4*k,by unfold k; omega,e⟩

#print axioms Delayed.arbitrarilyLate
end Delayed
