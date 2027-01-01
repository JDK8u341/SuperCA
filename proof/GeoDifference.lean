-- Any sequence whose d-step differences eventually stabilize (or even
-- become periodic) is predictable from a finite window and a finite clock.
-- Thus no order of finite differences can make the sawtooth periodic.
import GeoMemory
set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace SuperCA.Geometric
open Region Space

def difference (d : Nat) (f : Nat → Nat) : Nat → Nat → Int
  | 0,s => f s
  | k+1,s => difference d f k (s+d) - difference d f k s

theorem leading {f : Nat → Nat} {d s t : Nat} (hd : 0 < d) (k : Nat)
    (window : ∀ i, i < k*d → f (s+i) = f (t+i)) :
    difference d f k s - difference d f k t =
      (f (s+k*d):Int) - f (t+k*d) := by
  induction k generalizing s t with
  | zero => simp [difference]
  | succ k ih =>
    rw [Nat.succ_mul] at window ⊢
    have prev := ih (s := s) (t := t) (fun i hi => window i (by omega))
    rw [window _ (by omega),Int.sub_self] at prev
    have after := ih (s := s+d) (t := t+d) (by
      intro i hi
      rw [Nat.add_assoc,Nat.add_assoc]
      exact window _ (by omega))
    rw [Nat.add_assoc s,Nat.add_assoc t,Nat.add_comm d (k*d)] at after
    rw [difference,difference]
    omega

theorem Ambiguous.differences {b : Board} (a : Ambiguous b)
    (f : Nat → Nat) (hf : ∀ t, Population (run b t) (f t))
    (T k d p : Nat) (hd : 0 < d) (hp : 0 < p) :
    ∃ s t, T ≤ s ∧ s < t ∧ s%p = t%p ∧ difference d f k s ≠ difference d f k t := by
  obtain ⟨s,t,late,lt,phase,window,diff⟩ := a f hf T (k*d) p hp
  refine ⟨s,t,late,lt,phase,?_⟩
  have e := leading hd _ window
  omega

theorem Ambiguous.notPeriodic {b : Board} (a : Ambiguous b)
    (f : Nat → Nat) (hf : ∀ t, Population (run b t) (f t))
    (T k d p : Nat) (hd : 0 < d) (hp : 0 < p) :
    ¬ ∀ s, T ≤ s → difference d f k (s+p) = difference d f k s := by
  intro period
  obtain ⟨s,t,late,lt,phase,diff⟩ := a.differences f hf T k d p hd hp
  have shift (n : Nat) : difference d f k (s+p*n) = difference d f k s := by
    induction n with
    | zero => simp
    | succ n ih => rw [Nat.mul_succ,← Nat.add_assoc,period _ (by omega),ih]
  have a := Nat.mod_add_div s p
  have c := Nat.mod_add_div t p
  have e : s+p*(t/p-s/p) = t := by
    rw [Nat.mul_sub]; omega
  exact diff (e ▸ (shift (t/p-s/p)).symm)

#print axioms SuperCA.Geometric.Ambiguous.differences
#print axioms SuperCA.Geometric.Ambiguous.notPeriodic
end SuperCA.Geometric
