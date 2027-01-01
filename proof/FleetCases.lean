-- A successful *negative* growth proof. The independent prediction for
-- this seed has the correct census at 110, even as its cells go wrong.
import FleetGrowth
import Passing
import MeetingGrowth
set_option autoImplicit false
set_option maxHeartbeats 1800000
namespace FleetCases
open Space Region SuperCA.Fleet Passing.Swap

def certificate := include_str "../certificates/same-count.scv"
def model : Model := ⟨3072,12⟩

theorem parsed : parse certificate = some model := by native_decide
theorem fromScratch : search initial 3072 periods = some model := by native_decide
theorem proved : Sound initial model := search_sound fromScratch
theorem replay : verifyFile source certificate = true := by
  have grid : rectangle source = true := by native_decide
  rw [verifyFile,Bool.and_eq_true,parsed]
  refine ⟨by rw [grid]; rfl,?_⟩
  exact proved.accepted

theorem phases :
    let gs := groups initial model
    gs.length = 5 ∧ (List.range model.period).all
      (fun r => mass (phase r gs) == 1496) = true := by native_decide

theorem flat (t : Nat) (ht : 3072 ≤ t) : Population (actual t) 1496 := by
  have h := proved.size t
  have hp : 0 < model.period := by decide
  have p := phases.2
  simp only [List.all_eq_true,List.mem_range,beq_iff_eq] at p
  have later : ¬ t < model.start := Nat.not_lt.mpr ht
  simp only [population,SuperCA.Fleet.frame,ite_eq_right later,p _ (Nat.mod_lt (t-model.start) hp)] at h
  exact h

theorem allCells (t : Nat) : actual t = (load initial model 255 t).1 :=
  (load_sound proved _ _).1

theorem allCounts (t : Nat) (ht : 3072 ≤ t) : (load initial model 255 t).2 = 1496 :=
  population_unique (load_sound proved _ _).2 (flat t ht)

theorem collapse : ¬ SuperCA.Growth.Quadratic (live initial) := notQuadratic proved

theorem noRegion (w : SuperCA.Program) : SuperCA.check initial w ≠ true := reject proved w

theorem noEncounter (w : SuperCA.Meeting.Model) : SuperCA.Meeting.check initial w ≠ true :=
  fun h => collapse (SuperCA.Meeting.quadratic h)

theorem failureAndRecovery : (∀ t : Nat, t < 110 → actual t = prediction t) ∧
    Population (actual 110) 4173 ∧ Population (prediction 110) 4173 ∧
    (∀ p : P, actual 110 p.x p.y ≠ prediction 110 p.x p.y ↔ p = born ∨ p = lost) ∧
    ∀ t : Nat, 3072 ≤ t → Population (actual t) 1496 :=
  ⟨before,equalCensus.1,equalCensus.2,twoErrors,flat⟩

#print axioms FleetCases.replay
#print axioms FleetCases.allCells
#print axioms FleetCases.flat
#print axioms FleetCases.collapse
#print axioms FleetCases.failureAndRecovery
end FleetCases
