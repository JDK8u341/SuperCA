import Adversarial
import LayerInput
set_option autoImplicit false
set_option maxHeartbeats 1500000
open Space Region Region.Layer
namespace Delayed
def block : List P := [⟨0,0⟩,⟨0,1⟩,⟨1,0⟩,⟨1,1⟩]
def main := live DenseA.initial
def offset (k : Nat) : P := ⟨-2*(k:Int),0⟩
def fixedBlock (k : Nat) := shift (offset k) (live block)
def predicted (k t : Nat) := union (fixedBlock k) (run main t)
def actual (k t : Nat) := run (predicted k 0) t

theorem stable (k : Nat) : step (fixedBlock k) = fixedBlock k := by
  have h : run (live block) 1 = live block := connected (by native_decide)
  unfold fixedBlock
  rw [move_step]
  exact congrArg (shift (offset k)) h

def sameFrames : List P → List P → Nat → Bool
  | _,_,0 => true
  | a,b,n+1 => sameLive a (block++b) && sameFrames (sparseStep a) (sparseStep b) n

theorem tested : sameFrames (simulate seed 0) (simulate DenseA.initial 0) 104 = true := by
  native_decide

theorem agree (t n : Nat)
    (h : sameFrames (simulate seed t) (simulate DenseA.initial t) n = true)
    (j : Nat) (lo : t ≤ j) (hi : j < t+n) :
    run (live seed) j = predicted 0 j := by
  induction n generalizing t with
  | zero => omega
  | succ n ih =>
    rw [sameFrames,Bool.and_eq_true] at h
    by_cases eq : j = t
    · subst j
      unfold predicted main
      rw [← simCorrect,← simCorrect,sameLive_sound (simND _ _) h.1]
      funext x y
      rw [Bool.eq_iff_iff,union,Bool.or_eq_true,fixedBlock,offset,shift,
        Int.natCast_zero,Int.mul_zero,Int.sub_zero,Int.sub_zero,live_spec _ ⟨x,y⟩,
        List.mem_append,live_spec _ ⟨x,y⟩,live_spec _ ⟨x,y⟩]
    · exact ih (t+1) h.2 (by omega) (by omega)

-- All cells on the infinite plane agree, for *every* one of these times.
theorem fooledEveryCell (t : Nat) (ht : t < 104) :
    run (live seed) t = predicted 0 t := agree 0 104 tested t (by omega) ht

theorem localBreak :
    step (predicted 0 103) 2 1 = true ∧ predicted 0 104 2 1 = false := by
  constructor
  · rw [← fooledEveryCell 103 (by decide)]
    exact newCell.1
  · unfold predicted main
    rw [union,newCell.2]
    decide +kernel

def falseCut : Cut := ⟨⟨-1,-1⟩,-2,⟨0,0⟩,none⟩
def body : Spec := {DenseA.model with start := 0}
def root := simulate seed 56
def high := top falseCut root
def low := rest falseCut root

-- The false hypothesis passes the WHOLE one-period separation, translation
-- and core checks. Only the bound on future relative motion rules it out.
theorem speedNeeded :
    joint falseCut.normal (high.map (fun p => add p falseCut.delta))
      (distinct high) (distinct low) body.period = true ∧
    Region.verify low body = true ∧
    bounded body [] falseCut.normal (proj falseCut.normal falseCut.delta) = false ∧
    test body root [falseCut] = false := by native_decide

#print axioms Delayed.fooledEveryCell
#print axioms Delayed.speedNeeded
end Delayed
