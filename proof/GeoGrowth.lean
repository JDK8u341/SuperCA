-- Every arithmetic progression sees both unbounded peaks and arbitrarily
-- late returns to a bounded population. The bounds need not depend on phase.
import GeoPeaks
import LinearGrowth
set_option autoImplicit false
set_option maxHeartbeats 2200000
namespace SuperCA.Geometric
open Region Space

theorem offset {d r : Nat} (hr : r < d) (s : Nat) :
    ∃ u, u < d ∧ (s+u)%d = r := by
  have hs := Nat.mod_lt s (show 0 < d by omega)
  by_cases h : s%d ≤ r
  · refine ⟨r-s%d,by omega,?_⟩
    rw [Nat.add_mod,Nat.mod_eq_of_lt (show r-s%d < d by omega),
      Nat.add_sub_of_le h,Nat.mod_eq_of_lt hr]
  · refine ⟨r+d-s%d,by omega,?_⟩
    rw [Nat.add_mod,Nat.mod_eq_of_lt (show r+d-s%d < d by omega),
      Nat.add_sub_of_le (show s%d ≤ r+d by omega),Nat.add_mod_right,Nat.mod_eq_of_lt hr]

namespace Sawtooth
variable {b : Board}

theorem peaks (h : Sawtooth b) {d r : Nat} (hr : r < d) (T K : Nat) :
    ∃ t m, T ≤ t ∧ t%d = r ∧ Population (run b t) m ∧ K < m := by
  obtain ⟨p,f,hp,above,showsUp⟩ := h
  let n := (K+1)*p
  obtain ⟨s,hs,window⟩ := showsUp T (n+d)
  obtain ⟨u,hu,eq⟩ := offset hr (s+n)
  refine ⟨s+(n+u),f (n+u),by omega,by rw [← Nat.add_assoc]; exact eq,
    window _ (by omega),?_⟩
  exact Nat.le_trans ((Nat.le_div_iff_mul_le hp).mpr (Nat.le_add_right n u)) (above _)

theorem valleys (h : Sawtooth b) (d : Nat) :
    ∃ k, ∀ r, r < d → ∀ T, ∃ t m,
      T ≤ t ∧ t%d = r ∧ Population (run b t) m ∧ m ≤ k := by
  obtain ⟨p,f,_,_,showsUp⟩ := h
  obtain ⟨k,_,bound⟩ := Growth.bounded f d
  refine ⟨k,fun r hr T => ?_⟩
  obtain ⟨s,hs,window⟩ := showsUp T d
  obtain ⟨u,hu,eq⟩ := offset hr s
  exact ⟨s+u,f u,by omega,eq,window _ (by omega),bound u hu⟩

theorem unbounded (h : Sawtooth b) : ¬ Fleet.Bounded b := by
  rintro ⟨k,pop⟩
  obtain ⟨t,m,_,_,a,hi⟩ := h.peaks (show 0 < 1 by decide) 0 k
  obtain ⟨_,c,lo⟩ := pop t
  have := population_unique a c
  omega

theorem sublinear_returns (h : Sawtooth b) (T L : Nat) :
    ∃ t m, T ≤ t ∧ Population (run b t) m ∧ L*m < t := by
  obtain ⟨k,seen⟩ := h.valleys 1
  obtain ⟨t,m,late,_,a,small⟩ := seen 0 (by decide) (T+L*k+1)
  have := Nat.mul_le_mul_left L small
  exact ⟨t,m,by omega,a,by omega⟩

theorem notLinear (h : Sawtooth b) : ¬ Linear.LinearBound b := by
  rintro ⟨T,L,_,_,_,get⟩
  obtain ⟨t,m,late,a,small⟩ := h.sublinear_returns T L
  obtain ⟨n,c,large,_⟩ := get t late
  rw [population_unique c a] at large
  omega

theorem notQuadratic (h : Sawtooth b) : ¬ Growth.Quadratic b := by
  rintro ⟨T,L,_,_,_,get⟩
  obtain ⟨t,m,late,a,small⟩ := h.sublinear_returns T L
  obtain ⟨n,c,large,_⟩ := get t late
  rw [population_unique c a] at large
  have := Nat.le_mul_of_pos_right t (show 0 < t by omega)
  omega

end Sawtooth

theorem reject {xs : Pic} {m : Model} (ok : Sound xs m) (c : Program) :
    SuperCA.check xs c ≠ true := fun h => (peaks ok).notQuadratic (Growth.certified h)

#print axioms SuperCA.Geometric.Sawtooth.peaks
#print axioms SuperCA.Geometric.Sawtooth.valleys
#print axioms SuperCA.Geometric.reject
end SuperCA.Geometric
