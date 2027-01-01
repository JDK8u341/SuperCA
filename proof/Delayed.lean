-- A fixed number of initial steps lets us choose every first error time
-- above the threshold, without constraining its residue modulo four.
import Census
import Points
set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace TimedEncounter
open Region Space SuperCA Overtake

def distance (T : Nat) := (T-110)/4
def phase (T : Nat) := 113+distance T*4-T
def seed (T : Nat) := simulate (Beyond.sparse (distance T)) (phase T)
def forecast (T t : Nat) := predict false (distance T) (t+phase T)
def witness (T : Nat) : P := ⟨83+2*distance T,56+distance T⟩

theorem arithmetic (T : Nat) (ht : 113 ≤ T) :
    T+phase T = 113+distance T*4 ∧ phase T < 4 := by
  unfold phase distance
  omega

theorem trajectory (T t : Nat) :
    run (live (seed T)) t = actual false (distance T) (t+phase T) := by
  rw [seed,simCorrect,Beyond.finite,← run_add,Nat.add_comm]
  rfl

theorem first (T : Nat) (ht : 113 ≤ T) :
    (∀ t : Nat, t < T → run (live (seed T)) t = forecast T t) ∧
    run (live (seed T)) T (witness T).x (witness T).y = true ∧
    forecast T T (witness T).x (witness T).y = false := by
  have e := (arithmetic T ht).1
  constructor
  · intro t h
    rw [trajectory]
    exact correctUntil _ _ _ (.inr (by omega))
  rw [trajectory,forecast,e]
  exact firstError _

theorem corrected (T t : Nat) :
    run (live (seed T)) t = Recovery.corrected (distance T) (t+phase T) ∧
    Population (run (live (seed T)) t) (Recovery.size (distance T) (t+phase T)) := by
  rw [trajectory]
  exact ⟨Recovery.allCells _ _,Recovery.population _ _⟩

theorem excess (T : Nat) (ht : 113 ≤ T) :
    Population (run (live (seed T)) T)
      (5+Recovery.horizontal (T+phase T)+Recovery.bodyCount (T+phase T)+1) := by
  have a := (corrected T T).2
  rw [(arithmetic T ht).1,Recovery.firstExcess] at a
  rwa [(arithmetic T ht).1]

theorem coeff : Recovery.base.start = 56 ∧ Recovery.base.period = 4 ∧
    Recovery.base.coef 1 = ⟨1513,150,8⟩ := by native_decide

theorem atTarget (T : Nat) (ht : 113 ≤ T) :
    Population (run (live (seed T)) T)
      (4*distance T*distance T + 258*distance T + 4359) := by
  let k := distance T
  have h := ((verify_quadratic Recovery.checkBase 1 (by rw [coeff.2.1]; decide)).2 (k+14)).1
  rw [coeff.1,coeff.2.1,coeff.2.2,show 56+(1+(k+14)*4) = 113+k*4 by omega] at h
  have b := population_unique (Recovery.body (113+k*4)) h
  have a := excess T ht
  rw [(arithmetic T ht).1,b] at a
  have val : 5+Recovery.horizontal (113+k*4)+(Poly.mk 1513 150 8).eval (k+14)+1 =
      4*k*k+258*k+4359 := by
    simp only [Recovery.horizontal,Poly.eval]
    have e := twiceChoose (k+14)
    rw [show 4*k*k+258*k+4359 = 4*((k+14)*(k+14))+146*(k+14)+1531 by grind]
    omega
  rwa [val] at a

theorem after {b : Board} (growth : Growth.Quadratic b) (j : Nat) :
    Growth.Quadratic (run b j) := by
  obtain ⟨T,L,U,hl,hu,h⟩ := growth
  refine ⟨T+j,L,U*4,hl,by omega,fun t ht => ?_⟩
  obtain ⟨m,p,lo,hi⟩ := h (j+t) (by omega)
  rw [← run_add]
  refine ⟨m,p,Nat.le_trans (Nat.mul_le_mul (by omega) (by omega)) lo, Nat.le_trans hi ?_⟩
  rw [Nat.mul_assoc,show 4*(t*t) = (2*t)*(2*t) by grind]
  exact Nat.mul_le_mul_left U (Nat.mul_le_mul (by omega) (by omega))

theorem quadratic (T : Nat) : Growth.Quadratic (live (seed T)) := by
  rw [seed,simCorrect,Beyond.finite]
  exact after (Recovery.growth _) _

theorem everyHorizon (n : Nat) : ∃ T : Nat, n < T ∧ Growth.Quadratic (live (seed T)) ∧
    (∀ t : Nat, t < T → run (live (seed T)) t = forecast T t) ∧
    run (live (seed T)) T ≠ forecast T T := by
  let T := n+113
  have a := first T (by unfold T; omega)
  refine ⟨T,by unfold T; omega,quadratic _,a.1,fun h => ?_⟩
  have e := a.2.1
  rw [h,a.2.2] at e
  contradiction

def file := include_str "../examples/beyond.xy"
theorem exampleFile : (Points.parse file).isSome = true ∧
    sameLive (seed (2^64)) ((Points.parse file).getD []) = true := by native_decide

theorem found : (Points.solve ((Points.parse file).getD []) 64).isSome = true := by
  native_decide

-- Tie the literal example file, accepted reader and analytic solution
-- together. This proves agreement for every coordinate and every time.
theorem fileQueries : ∃ xs read, Points.parse file = some xs ∧
    Points.solve xs 64 = some read ∧ ∀ t : Nat,
      (read t).1 = Recovery.corrected Beyond.delay (t+1) ∧
      (read t).2 = Recovery.size Beyond.delay (t+1) := by
  have a := exampleFile
  have b := found
  cases e : Points.parse file with
  | none => simp [e] at a
  | some xs =>
    simp only [e,Option.getD_some] at a b
    have he := sameLive_sound (xs := seed (2^64)) (simND _ _) a.2
    cases r : Points.solve xs 64 with
    | none => simp [r] at b
    | some read =>
      refine ⟨xs,read,rfl,r,fun t => ?_⟩
      have z := Points.sound r t
      rw [← he] at z
      have c := corrected (2^64) t
      rw [show distance (2^64) = Beyond.delay by decide +kernel,
          show phase (2^64) = 1 by decide +kernel] at c
      exact ⟨z.1.symm.trans c.1,population_unique z.2 c.2⟩

#print axioms TimedEncounter.fileQueries
#print axioms TimedEncounter.first
#print axioms TimedEncounter.corrected
#print axioms TimedEncounter.atTarget
#print axioms TimedEncounter.after
#print axioms TimedEncounter.everyHorizon
end TimedEncounter
