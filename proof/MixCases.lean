-- A concrete counterexample for the synchronized region language. The
-- initial rectangle and the proposed decomposition are the only inputs.
import MixKind
set_option autoImplicit false
set_option maxHeartbeats 2200000
namespace MixCases
open Region Space SuperCA.Mix

def source := include_str "../examples/mixed.txt"
def cert := include_str "../certificates/mixed.scu"
def initial := cells source
def model := (parse initial cert).getD default
def extent : Extent := ⟨398,597⟩

theorem dims : extent.matches source = true := by native_decide
theorem checked : verifyFile source cert = true := by native_decide
theorem hybrid : model.hybrid = true := by native_decide
theorem valid : Sound initial model := file_sound checked
theorem cellsAt (t : Nat) : run (live initial) t = board initial t model := valid.full t
theorem valueAt (t : Nat) : Population (run (live initial) t) (population initial t model) :=
  valid.size t

theorem grows : SuperCA.Growth.Quadratic (live initial) := (outside dims valid hybrid).1
theorem noProgram (w : SuperCA.Program) : SuperCA.check initial w ≠ true :=
  (outside dims valid hybrid).2 w
theorem complex : Signal.Irregular (live initial) := irregular valid hybrid

theorem noPeriodicDifferences (T k d p : Nat) (hd : 0 < d) (hp : 0 < p) :
    ¬ Signal.Periodic
      (SuperCA.Geometric.difference d (fun t => population initial t model) k) T p :=
  complex.noDifferences _ valueAt T k d p hd hp

theorem noLinear (T p : Nat) (hp : 0 < p) (last : Int) (ne : last ≠ 0) (coeff : List Int) :
    ¬ Signal.Periodic (Signal.linear last coeff
      (Signal.cast (fun t => population initial t model))) T p :=
  complex.noLinear _ valueAt T p hp last ne coeff

private theorem instantiate {xs : List P} {w : Model} (ok : Sound xs w) (t n : Nat)
    (h : population xs t w = n) : Population (run (live xs) t) n := by
  rw [← h]
  exact ok.size t

theorem values : population initial (2^64) model =
    708921597751955150447603025313689196 ∧
    population initial (10^100) model =
    208333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333341503671447143109820944872529302591425726593389670907124442056964177407458750132561187692470985411911 := by native_decide

theorem beyond64 : Population (run (live initial) (2^64))
    708921597751955150447603025313689196 :=
  instantiate valid _ _ values.1

theorem huge : Population (run (live initial) (10^100))
    208333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333341503671447143109820944872529302591425726593389670907124442056964177407458750132561187692470985411911 :=
  instantiate valid _ _ values.2

#print axioms MixCases.grows
#print axioms MixCases.noProgram
#print axioms MixCases.noPeriodicDifferences
#print axioms MixCases.noLinear
#print axioms MixCases.huge
end MixCases
