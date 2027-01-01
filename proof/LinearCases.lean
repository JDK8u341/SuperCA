-- A fixed source, two opposite streams and a moving source leaving
-- debris. All three use the same parser, checker and orbit proof.
import LinearGrowth
set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace LinearCases
open Region Space SuperCA.Linear

theorem addBatch {xs : List P} {w : Model} (ok : Sound xs w) {k : Nat}
    (rate : (List.range w.period).all
      (fun r => SuperCA.Fleet.mass (SuperCA.Fleet.phase r w.emissions) == k) = true)
    (t : Nat) (ht : w.start ≤ t) :
    Population (run (live xs) (t+w.period)) (population xs t w + k) := by
  have v := solution ok.accepted
  let r := (t-w.start)%w.period
  let n := (t-w.start)/w.period
  have hr : r < w.period := Nat.mod_lt _ v.pos
  have ht' : w.start+r+n*w.period = t := decomposition w t ht
  have h := v.size r hr (n+1)
  have g := v.size r hr n
  have e := population_unique (ok.size t) (ht' ▸ g : Population (run (live xs) t) _)
  simp only [List.all_eq_true,List.mem_range,beq_iff_eq] at rate
  rw [Nat.succ_mul,← Nat.add_assoc,ht',Nat.succ_mul,← Nat.add_assoc,← e,rate r hr] at h
  exact h

namespace Gun
def source := include_str "../examples/gun.txt"
def certificate := include_str "../certificates/gun.sce"
def initial := cells source
def model := (parse certificate).getD default

theorem checked : verifyFile source certificate = true := by native_decide
theorem valid : Sound initial model := file_sound checked
theorem noQuadratic : ¬ SuperCA.Growth.Quadratic (live initial) := notQuadratic valid
theorem grows : LinearBound (live initial) := linear valid
theorem allCells (t : Nat) : run (live initial) t = (load initial model 255 t).1 :=
  (load_sound valid _ _).1

theorem recurrence (t : Nat) (ht : 0 ≤ t) :
    Population (run (live initial) (t+120)) (population initial t model + 20) := by
  have hp : model.period = 120 := by native_decide
  have hs : model.start = 0 := by native_decide
  rw [← hp]
  apply addBatch valid _ t (hs.symm ▸ ht)
  native_decide

theorem beyond : Population (run (live initial) (2^64)) 3074457345618258644 := by
  have h : population initial (2^64) model = 3074457345618258644 := by native_decide
  rw [← h]
  exact valid.size _

#print axioms LinearCases.Gun.recurrence
#print axioms LinearCases.Gun.beyond
end Gun

namespace Twins
def source := include_str "../twin-guns64.txt"
def certificate := include_str "../certificates/twin-guns.sce"
def initial := cells source
def model := (parse certificate).getD default

theorem checked : verifyFile source certificate = true := by native_decide
theorem valid : Sound initial model := file_sound checked
theorem noQuadratic : ¬ SuperCA.Growth.Quadratic (live initial) := notQuadratic valid
theorem grows : LinearBound (live initial) := linear valid
theorem allCells (t : Nat) : run (live initial) t = (load initial model 255 t).1 :=
  (load_sound valid _ _).1

theorem recurrence (t : Nat) (ht : 0 ≤ t) :
    Population (run (live initial) (t+60)) (population initial t model + 20) := by
  have hp : model.period = 60 := by native_decide
  have hs : model.start = 0 := by native_decide
  rw [← hp]
  apply addBatch valid _ t (hs.symm ▸ ht)
  native_decide

theorem beyond : Population (run (live initial) (2^64)) 6148914691236517288 := by
  have h : population initial (2^64) model = 6148914691236517288 := by native_decide
  rw [← h]
  exact valid.size _

#print axioms LinearCases.Twins.recurrence
#print axioms LinearCases.Twins.beyond
end Twins

namespace Puffer
def source := include_str "../examples/seed9553.txt"
def certificate := include_str "../certificates/puffer.sce"
def initial := cells source
def model := (parse certificate).getD default

theorem checked : verifyFile source certificate = true := by native_decide
theorem valid : Sound initial model := file_sound checked
theorem noQuadratic : ¬ SuperCA.Growth.Quadratic (live initial) := notQuadratic valid
theorem grows : LinearBound (live initial) := linear valid
theorem allCells (t : Nat) : run (live initial) t = (load initial model 255 t).1 :=
  (load_sound valid _ _).1

theorem recurrence (t : Nat) (ht : 4096 ≤ t) :
    Population (run (live initial) (t+288)) (population initial t model + 32) := by
  have hp : model.period = 288 := by native_decide
  have hs : model.start = 4096 := by native_decide
  rw [← hp]
  apply addBatch valid _ t (hs.symm ▸ ht)
  native_decide

theorem beyond : Population (run (live initial) (2^64)) 2049638230412172937 := by
  have h : population initial (2^64) model = 2049638230412172937 := by native_decide
  rw [← h]
  exact valid.size _

theorem benchmark : Population (run (live initial) (2^64-1)) 2049638230412172936 ∧
    run (live initial) (2^64-1) 32 32 = false := by
  have h : population initial (2^64-1) model = 2049638230412172936 ∧
      board initial (2^64-1) model 32 32 = false := by native_decide
  constructor
  · rw [← h.1]; exact valid.size _
  · rw [valid.full]; exact h.2

#print axioms LinearCases.Puffer.recurrence
#print axioms LinearCases.Puffer.beyond
end Puffer

end LinearCases
