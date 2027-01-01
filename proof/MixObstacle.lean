-- In a mixed orbit a third difference removes the chart exactly. The
-- sawtooth still has arbitrarily long matching windows that then diverge.
import MixTrend
set_option autoImplicit false
set_option maxHeartbeats 2600000
namespace SuperCA.Mix.Signal
open Space Region Geometric

def Irregular (b : Board) : Prop :=
  ∃ r : Nat, 0 < r ∧ ∀ f, counts b f → Ambiguity (third r (cast f))

theorem hide {r T : Nat} {f g : Series} (pos : 0 < r) (bad : Ambiguity g)
    (h : ∀ s, T ≤ s → third r f s = third r g s) : Ambiguity (third r f) := by
  intro S n p hp
  obtain ⟨s,t,late,lt,same,window,diff⟩ := bad (T+S) (n+r+r+r) p hp
  refine ⟨s,t,by omega,lt,same,?_,?_⟩
  · intro i hi
    rw [h _ (by omega),h _ (by omega)]
    simp only [third,delta,Nat.add_assoc]
    rw [window i (by omega),window (i+r) (by omega),
      window (i+(r+r)) (by omega),window (i+(r+(r+r))) (by omega)]
  · rw [h _ (by omega),h _ (by omega)]
    simp only [third,delta,Nat.add_assoc] at diff ⊢
    rw [window n (by omega),window (n+r) (by omega),window (n+(r+r)) (by omega)]
    omega

theorem mix {u v b : Board} {c g : Nat → Nat} (regular : Trend u) (chaos : Ambiguous v)
    (hc : counts u c) (hg : counts v g) (both : counts b (fun t => c t + g t)) :
    Irregular b := by
  obtain ⟨T,r,pos,steady⟩ := regular
  refine ⟨r,pos,fun f hf => ?_⟩
  have bad : Ambiguity (cast g) := by
    intro S n p hp
    obtain ⟨s,t,late,lt,phase,window,diff⟩ := chaos g hg S n p hp
    exact ⟨s,t,late,lt,phase,fun i hi => congrArg Int.ofNat (window i hi),by unfold cast; omega⟩
  apply hide (T:=T) pos bad
  intro s hs
  have link (i : Nat) : f i = c i + g i := population_unique (hf i) (both i)
  have zero := steady c hc s hs
  simp only [third,delta,cast,link,Int.natCast_add] at zero ⊢
  omega

variable {b : Board}
theorem Irregular.noDifferences (a : Irregular b) (f : Nat → Nat) (hf : counts b f)
    (T k d p : Nat) (hd : 0 < d) (hp : 0 < p) : ¬ Periodic (difference d f k) T p := by
  obtain ⟨_,_,w⟩ := a
  rw [← difference_eq]
  exact obstruction (w f hf) (order_sensitive hd k) T p hp

theorem Irregular.noLinear (a : Irregular b) (f : Nat → Nat) (hf : counts b f)
    (T p : Nat) (hp : 0 < p) (last : Int) (ne : last ≠ 0) (as : List Int) :
    ¬ Periodic (linear last as (cast f)) T p := by
  obtain ⟨_,_,w⟩ := a
  exact obstruction (w f hf) (linear_sensitive ne as) T p hp

theorem Irregular.noTrend (a : Irregular b) (f : Nat → Nat) (hf : counts b f) :
    ¬ Trend b := by
  rintro ⟨T,p,hp,zero⟩
  apply a.noDifferences f hf T 3 p 1 hp (by decide)
  rw [← difference_eq]
  change Periodic (third p (cast f)) T 1
  intro t ht
  rw [zero f hf t ht,zero f hf _ (by omega)]

theorem Irregular.reject {xs : Pic} (a : Irregular (live xs)) (w : Program) :
    SuperCA.check xs w ≠ true := by
  intro ok
  have h := SuperCA.check_sound ok
  exact a.noTrend (fun t => SuperCA.population xs t w) h.size (trend h)

#print axioms SuperCA.Mix.Signal.mix
#print axioms SuperCA.Mix.Signal.Irregular.noDifferences
#print axioms SuperCA.Mix.Signal.Irregular.noLinear
#print axioms SuperCA.Mix.Signal.Irregular.reject
end SuperCA.Mix.Signal
