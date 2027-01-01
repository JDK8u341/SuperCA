-- The two deceptive prefixes end with different bounded censuses.
-- Derive both from the numerical certificates and also from search.
import FleetGrowth
import ContactTrap
import Transient
set_option autoImplicit false
set_option maxHeartbeats 1600000
namespace FleetLimits
open Space Region SuperCA.Fleet

def lateCert := include_str "../certificates/late-block.scv"
def contactCert := include_str "../certificates/contact-bad.scv"
def lateModel : Model := ⟨6144,12⟩
def contactModel : Model := ⟨4096,24⟩
def contact := ContactCases.Trap.seed

theorem lateFound : search Delayed.seed 6144 periods = some lateModel := by native_decide
theorem contactFound : search contact 4096 periods = some contactModel := by native_decide

theorem replay {s c : String} {w : Model} (grid : rectangle s = true)
    (read : parse c = some w) (solved : Sound (cells s) w) : verifyFile s c = true := by
  rw [verifyFile,Bool.and_eq_true,read]
  exact ⟨by rw [grid]; rfl,solved.accepted⟩

theorem lateValid : verifyFile Delayed.source lateCert = true :=
  replay (by native_decide) (by native_decide) (search_sound lateFound)

theorem contactValid : verifyFile ContactCases.wrong contactCert = true :=
  replay (by native_decide) (by native_decide) (search_sound contactFound)

def numbers (xs : List P) (w : Model) (count : Nat → Nat) :=
  let gs := groups xs w
  (List.range w.period).all fun r => mass (phase r gs) == count r

theorem census {xs : List P} {w : Model} {f : Nat → Nat} (v : Sound xs w)
    (h : numbers xs w f = true) (t : Nat) (ht : w.start ≤ t) :
    Population (run (live xs) t) (f ((t-w.start)%w.period)) := by
  have hp : 0 < w.period := by
    have e := v.accepted
    simp only [check,Bool.and_eq_true,decide_eq_true_eq] at e
    exact e.1
  simp only [numbers,List.all_eq_true,List.mem_range,beq_iff_eq] at h
  have c := v.size t
  simp only [population,SuperCA.Fleet.frame,ite_eq_right (Nat.not_lt.mpr ht),
    h _ (Nat.mod_lt (t-w.start) hp)] at c
  exact c

theorem countsLate : numbers Delayed.seed lateModel (fun _ => 3075) = true := by native_decide
theorem countsContact :
    numbers contact contactModel (fun r => 1865+5*(r%2)) = true := by native_decide

theorem constant (t : Nat) (ht : 6144 ≤ t) :
    Population (run (live Delayed.seed) t) 3075 :=
  census (search_sound lateFound) countsLate t ht

theorem alternates (t : Nat) (ht : 4096 ≤ t) :
    Population (run (live contact) t) (1865+5*(t%2)) := by
  have c := census (search_sound contactFound) countsContact t ht
  have e : ((t-contactModel.start)%contactModel.period)%2 = t%2 := by
    unfold contactModel
    dsimp only
    omega
  rwa [e] at c

theorem neverFlat : ¬ ∃ T n : Nat, ∀ t : Nat, T ≤ t → Population (run (live contact) t) n := by
  rintro ⟨T,n,h⟩
  have a := population_unique (h (2*T+4096) (by omega)) (alternates _ (by omega))
  have b := population_unique (h (2*T+4097) (by omega)) (alternates _ (by omega))
  omega

theorem neither : ¬ SuperCA.Growth.Quadratic (live contact) ∧
    ¬ SuperCA.Growth.Quadratic (live Delayed.seed) :=
  ⟨notQuadratic (search_sound contactFound),notQuadratic (search_sound lateFound)⟩

#print axioms FleetLimits.constant
#print axioms FleetLimits.alternates
#print axioms FleetLimits.neverFlat
#print axioms FleetLimits.neither
end FleetLimits
