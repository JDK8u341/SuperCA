-- Fixed-length population memory fails even with a clock modulo any
-- positive period and after an arbitrary training interval. This concerns
-- counts alone. The geometric recurrence keeps spatial information.
import GeoGrowth
set_option autoImplicit false
set_option maxHeartbeats 2500000
namespace SuperCA.Geometric
open Region Space

def Ambiguous (b : Board) : Prop :=
  ∀ f : Nat → Nat, (∀ t, Population (run b t) (f t)) →
    ∀ T w d : Nat, 0 < d → ∃ s t, T ≤ s ∧ s < t ∧ s%d = t%d ∧
      (∀ i, i < w → f (s+i) = f (t+i)) ∧ f (s+w) ≠ f (t+w)

theorem duplicate (P : Nat → Prop) (d n : Nat)
    (often : ∀ T : Nat, ∃ s, T ≤ s ∧ P s ∧ s%d < n) :
    ∃ s t, P s ∧ P t ∧ s < t ∧ s%d = t%d := by
  induction n with
  | zero =>
    obtain ⟨_,_,_,h⟩ := often 0
    omega
  | succ n ih =>
    by_cases hit : ∃ s, P s ∧ s%d = n
    · obtain ⟨s,p,hs⟩ := hit
      by_cases another : ∃ t, s < t ∧ P t ∧ t%d = n
      · obtain ⟨t,lt,q,ht⟩ := another
        exact ⟨s,t,p,q,lt,hs.trans ht.symm⟩
      · apply ih
        intro T
        obtain ⟨t,late,q,h⟩ := often (T+s+1)
        have ne : t%d ≠ n := fun e => another ⟨t,by omega,q,e⟩
        exact ⟨t,by omega,q,by omega⟩
    · apply ih
      intro T
      obtain ⟨s,late,p,h⟩ := often T
      have ne : s%d ≠ n := fun e => hit ⟨s,p,e⟩
      exact ⟨s,late,p,by omega⟩

theorem same_blocks {b : Board} (v : Sawtooth b) (f : Nat → Nat)
    (hf : ∀ t, Population (run b t) (f t)) (T w d : Nat) (hd : 0 < d) :
    ∃ s t, T ≤ s ∧ s < t ∧ s%d = t%d ∧ ∀ i, i < w → f (s+i) = f (t+i) := by
  obtain ⟨_,g,_,_,again⟩ := v
  let P := fun s => T ≤ s ∧ ∀ i, i < w → f (s+i) = g i
  have often (j : Nat) : ∃ s, j ≤ s ∧ P s ∧ s%d < d := by
    obtain ⟨s,late,eq⟩ := again (j+T) w
    exact ⟨s,by omega,⟨by omega,fun i hi => population_unique (hf _) (eq i (by omega))⟩,
      Nat.mod_lt s hd⟩
  obtain ⟨s,t,⟨late,a⟩,⟨_,b⟩,lt,m⟩ := duplicate P d d often
  exact ⟨s,t,late,lt,m,fun i hi => (a i hi).trans (b i hi).symm⟩

theorem periodic_bound {f : Nat → Nat} {s t : Nat} (lt : s < t)
    (same : ∀ i, f (s+i) = f (t+i)) :
    ∃ k, ∀ j, f j ≤ k := by
  obtain ⟨k,_,early⟩ := Growth.bounded f t
  refine ⟨k,fun j => ?_⟩
  induction j using Nat.strongRecOn with
  | ind j ih =>
    by_cases h : j < t
    · exact early j h
    · have e := same (j-t)
      rw [Nat.add_sub_of_le (by omega)] at e
      rw [← e]
      exact ih _ (by omega)

theorem Sawtooth.ambiguous {b : Board} (v : Sawtooth b) : Ambiguous b := by
  intro f hf T w d hd
  obtain ⟨s,t,late,lt,phase,equal⟩ := same_blocks v f hf T w d hd
  apply Classical.byContradiction
  intro no
  have same (j : Nat) : f (s+j) = f (t+j) := by
    induction j using Nat.strongRecOn with
    | ind j ih =>
      by_cases h : j < w
      · exact equal j h
      · have ph : (s+(j-w))%d = (t+(j-w))%d := by
          rw [Nat.add_mod,phase,← Nat.add_mod]
        have e : f (s+(j-w)+w) = f (t+(j-w)+w) := by
          apply Classical.byContradiction
          intro bad
          refine no ⟨s+(j-w),t+(j-w),by omega,by omega,ph,?_,bad⟩
          intro i hi
          rw [Nat.add_assoc,Nat.add_assoc]
          exact ih _ (by omega)
        rwa [Nat.add_assoc,Nat.add_assoc,Nat.sub_add_cancel (by omega)] at e
  obtain ⟨k,hk⟩ := periodic_bound lt same
  exact v.unbounded ⟨k,fun j => ⟨_,hf j,hk j⟩⟩

#print axioms SuperCA.Geometric.Sawtooth.ambiguous
end SuperCA.Geometric
