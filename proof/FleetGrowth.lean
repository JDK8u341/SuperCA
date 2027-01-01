-- Bounded population is incompatible with quadratic growth. An accepted
-- negative witness also rules out every positive-growth certificate.
import FleetSearch
import Growth
set_option autoImplicit false
set_option maxHeartbeats 1400000
namespace SuperCA.Fleet
open Region Space

def Bounded (b : Board) : Prop :=
  ∃ k : Nat, ∀ t : Nat, ∃ n : Nat, Population (run b t) n ∧ n ≤ k

theorem bounded {xs : List P} {w : Model} (ok : Sound xs w) : Bounded (live xs) := by
  have hp : 0 < w.period := by
    have e := ok.accepted
    simp only [check,Bool.and_eq_true,decide_eq_true_eq] at e
    exact e.1
  obtain ⟨k,_,h⟩ := Growth.bounded (fun t => population xs t w) (w.start+w.period)
  refine ⟨k,fun t => ⟨_,ok.size t,?_⟩⟩
  by_cases early : t < w.start
  · exact h t (by omega)
  let r := (t-w.start)%w.period
  have hr : r < w.period := Nat.mod_lt _ hp
  have e : population xs t w = population xs (w.start+r) w := by
    simp only [population,frame,ite_eq_right early,
      ite_eq_right (show ¬w.start+r < w.start by omega),Nat.add_sub_cancel_left,
      Nat.mod_eq_of_lt hr]
    rfl
  rw [e]
  exact h _ (by omega)

theorem incompatible {b : Board} (bound : Bounded b) : ¬ Growth.Quadratic b := by
  obtain ⟨k,upper⟩ := bound
  rintro ⟨s,L,U,hl,hu,h⟩
  let t := s+L*k+1
  obtain ⟨m,p,le,_⟩ := h t (by unfold t; omega)
  obtain ⟨n,q,big⟩ := upper t
  have a := population_unique p q
  have c := Nat.mul_le_mul_left L big
  have d := Nat.le_mul_of_pos_right t (by unfold t; omega : 0 < t)
  subst m
  unfold t at *
  omega

theorem notQuadratic {xs : List P} {w : Model} (ok : Sound xs w) :
    ¬ Growth.Quadratic (live xs) := incompatible (bounded ok)

theorem reject {xs : List P} {w : Model} (ok : Sound xs w) (c : Program) :
    SuperCA.check xs c ≠ true := fun h => notQuadratic ok (Growth.certified h)

#print axioms SuperCA.Fleet.bounded
#print axioms SuperCA.Fleet.notQuadratic
#print axioms SuperCA.Fleet.reject
end SuperCA.Fleet
