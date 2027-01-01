-- Every chart of the old language has an eventual vanishing third
-- difference. A quadratic envelope alone does not imply this identity.
import MixSignal
import MixGrowth
set_option autoImplicit false
set_option maxHeartbeats 2400000
namespace SuperCA.Mix.Signal
open Region Space Geometric

def counts (b : Board) (f : Nat → Nat) := ∀ t, Population (run b t) (f t)
def cast (f : Nat → Nat) : Series := fun t => (f t : Int)
def Trend (b : Board) :=
  ∃ T p : Nat, 0 < p ∧ ∀ f, counts b f → ∀ t, T ≤ t → third p (cast f) t = 0

theorem vanish {p t n : Nat} {q : Poly} {f : Nat → Nat}
    (h : ∀ j : Nat, f (t+j*p) = q.eval (n+j)) : third p (cast f) t = 0 := by
  have a := h 0
  have b := h 1
  have c := h 2
  have d := h 3
  rw [Nat.zero_mul,Nat.add_zero,Nat.add_zero] at a
  rw [Nat.one_mul] at b
  rw [show t+2*p=t+p+p by omega] at c
  rw [show t+3*p=t+p+p+p by omega] at d
  have e := Region.quadratic q n
  have k : q.eval (n+3) + q.eval (n+1) = 2*q.eval (n+2)+q.second := Region.quadratic q (n+1)
  simp only [third,delta,cast,d,c,b,a]
  omega

theorem trend {xs : List P} {w : Program} (ok : SuperCA.Sound xs w) : Trend (live xs) := by
  refine ⟨start w,period w,ok.pos,?_⟩
  intro f hf t ht
  let p := period w
  let n := (t-start w)/p
  let r := (t-start w)%p
  have hr : r < p := Nat.mod_lt _ ok.pos
  have eq : start w+(r+n*p) = t := by
    unfold r n
    rw [Nat.mul_comm ((t-start w)/p),Nat.mod_add_div,Nat.add_sub_of_le ht]
  apply vanish (n:=n) (q:=weights xs r w)
  intro j
  have h := ((ok.growth r hr).2 (n+j)).1
  rw [Nat.add_mul,← Nat.add_assoc r,← Nat.add_assoc (start w),eq] at h
  exact population_unique (hf _) h

theorem prepend {b : Board} {s : Nat} (h : Trend (run b s)) : Trend b := by
  obtain ⟨T,p,pos,tail⟩ := h
  refine ⟨s+T,p,pos,?_⟩
  intro f hf t ht
  have c : counts (run b s) (fun i => f (s+i)) := by
    intro i
    rw [← run_add]
    exact hf _
  have a := tail _ c (t-s) (by omega)
  simpa only [third,delta,cast,← Nat.add_assoc,Nat.add_sub_of_le (show s ≤ t by omega)] using a

theorem chart {xs : Pic} {w : Region.Spec} {g : Fence} (ok : Sheet.check g xs w = true) :
    Trend (live xs) := by
  have a := trend (Sheet.solved ok)
  rw [Sheet.root,Blocks.simCorrect] at a
  exact prepend a

#print axioms SuperCA.Mix.Signal.trend
#print axioms SuperCA.Mix.Signal.chart
end SuperCA.Mix.Signal
