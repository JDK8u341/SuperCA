-- Uniform bounds over all phases. These certificates also prove that
-- neither a bounded nor a positive quadratic model can fit this seed.
import LinearIndex
import FleetGrowth
set_option autoImplicit false
set_option maxHeartbeats 1800000
namespace SuperCA.Linear
open Space Region

def LinearBound (b : Board) : Prop :=
  ∃ T L U : Nat, 0 < L ∧ 0 < U ∧ ∀ t : Nat, T ≤ t → ∃ m : Nat,
    Population (run b t) m ∧ t ≤ L*m ∧ m ≤ U*t

theorem bounds {s p r n a b : Nat} (hp : 0 < p) (hr : r < p)
    (ht : s+p ≤ s+r+n*p) (hb : 0 < b) :
    s+r+n*p ≤ (s+2*p)*(a+n*b) ∧ a+n*b ≤ (a+b)*(s+r+n*p) := by
  have hn : 0 < n := by
    cases n with
    | zero => simp at ht; omega
    | succ => omega
  have hi : s+r+n*p ≤ (s+2*p)*n := by
    rw [Nat.add_mul,Nat.mul_assoc,Nat.mul_comm p n]
    have := Nat.le_mul_of_pos_right s hn
    have := Nat.le_mul_of_pos_left p hn
    omega
  have lo : n ≤ s+r+n*p := by
    have := Nat.le_mul_of_pos_right n hp
    omega
  constructor
  · have := Nat.le_mul_of_pos_right n hb
    exact Nat.le_trans hi (Nat.mul_le_mul_left _ (by omega))
  · rw [Nat.add_mul,Nat.mul_comm n b]
    exact Nat.add_le_add (Nat.le_mul_of_pos_right _ (by omega)) (Nat.mul_le_mul_left _ lo)

theorem linear {xs : List P} {w : Model} (ok : Sound xs w) : LinearBound (live xs) := by
  have v := solution ok.accepted
  obtain ⟨u,hu,upper⟩ := Growth.bounded (fun i =>
    Fleet.mass (Fleet.phase i w.heads)+Fleet.mass (Fleet.phase i w.emissions)) w.period
  have hp := v.pos
  refine ⟨w.start+w.period,w.start+2*w.period,u,by omega,hu,fun t ht => ?_⟩
  let r := (t-w.start)%w.period
  let n := (t-w.start)/w.period
  have hr : r < w.period := Nat.mod_lt _ hp
  have eq : w.start+r+n*w.period = t := decomposition w t (by omega)
  rw [← eq] at ht ⊢
  have h := bounds (a := Fleet.mass (Fleet.phase r w.heads)) hp hr ht (v.nonempty r hr)
  exact ⟨_,v.size _ hr n,h.1,Nat.le_trans h.2 (Nat.mul_le_mul_right _ (upper r hr))⟩

theorem unbounded {b : Board} (h : LinearBound b) : ¬ Fleet.Bounded b := by
  obtain ⟨s,L,U,_,_,v⟩ := h
  rintro ⟨k,upper⟩
  obtain ⟨m,p,lo,_⟩ := v (s+L*k+1) (by omega)
  obtain ⟨n,q,hi⟩ := upper (s+L*k+1)
  have eq := population_unique p q
  subst n
  have := Nat.mul_le_mul_left L hi
  omega

theorem incompatible {b : Board} (h : LinearBound b) : ¬ Growth.Quadratic b := by
  obtain ⟨s,_,U,_,_,v⟩ := h
  rintro ⟨s',L,_,_,_,w⟩
  let t := s+s'+L*U+1
  obtain ⟨m,p,_,hi⟩ := v t (by unfold t; omega)
  obtain ⟨n,q,lo,_⟩ := w t (by unfold t; omega)
  have eq := population_unique p q
  subst n
  have e := Nat.mul_le_mul_left L hi
  rw [← Nat.mul_assoc] at e
  have := Nat.mul_lt_mul_of_pos_right (show L*U < t by unfold t; omega)
    (show 0 < t by unfold t; omega)
  omega

theorem notQuadratic {xs : List P} {w : Model} (ok : Sound xs w) :
    ¬ Growth.Quadratic (live xs) := incompatible (linear ok)

theorem reject {xs : List P} {w : Model} (ok : Sound xs w) (c : Program) :
    SuperCA.check xs c ≠ true := fun h => notQuadratic ok (Growth.certified h)

#print axioms SuperCA.Linear.linear
#print axioms SuperCA.Linear.unbounded
#print axioms SuperCA.Linear.reject
end SuperCA.Linear
