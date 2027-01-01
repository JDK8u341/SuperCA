-- Two gliders approach one another and briefly share a neighborhood
-- in front of a quadratic core. A nearby configuration passes 110 whole
-- frames and the next census, yet two cells of the next frame are wrong.
import RunIndex
import Growth
import PathDecision
set_option autoImplicit false
set_option maxHeartbeats 1700000
namespace Passing
open Space Region Region.Layer SuperCA

def source := include_str "../examples/pass-by.txt"
def cert := include_str "../certificates/pass-by.scj"
def seed := cells source
def model := (parse cert).getD default

theorem accepts : verifyFile source cert = true := by native_decide
theorem proven : Sound seed model := file_sound accepts
theorem allCells (t : Nat) : run (live seed) t = board seed t model := proven.full t
theorem grows : Growth.Quadratic (live seed) := Growth.certified proven.accepted

def separate (xs : List P) (left : Bool) :=
  xs.filter (fun p => decide (40 ≤ p.y) && (decide (p.x ≤ 32) == left))
def first := separate seed true
def second := separate seed false

theorem shared : ¬ Apart (run (live first) 85) (run (live second) 85) := by
  have both : ∃ p ∈ simulate first 85, ∃ q ∈ simulate second 85,
      p.x-2 ≤ q.x ∧ q.x ≤ p.x+2 ∧ p.y-2 ≤ q.y ∧ q.y ≤ p.y+2 := by native_decide
  obtain ⟨p,hp,q,hq,hx,ux,hy,uy⟩ := both
  rw [← simCorrect,← simCorrect]
  intro apart
  have := Region.Layer.disjoint (p := p) (q := q) apart ((live_spec _ p).mpr hp)
    ⟨hx,ux⟩ ⟨hy,uy⟩
  exact Bool.noConfusion (((live_spec _ q).mpr hq).symm.trans this)

namespace Swap
def source := include_str "../examples/same-count.txt"
def cert := include_str "../certificates/rejected/same-count.scj"
def initial := cells source
def ships := initial.filter fun p => decide (40 ≤ p.y)
def core := initial.filter fun p => decide (p.y < 40)
def actual (t : Nat) := run (live initial) t
def prediction (t : Nat) := union (run (live ships) t) (run (live core) t)

def compareFrames : List P → List P → List P → Nat → Bool
  | _,_,_,0 => true
  | x,a,b,n+1 => sameLive x (a++b) && compareFrames (sparseStep x) (sparseStep a) (sparseStep b) n

theorem join (a b : List P) : live (a++b) = union (live a) (live b) := by
  funext x y
  rw [Bool.eq_iff_iff,union,Bool.or_eq_true,live_spec _ ⟨x,y⟩,live_spec _ ⟨x,y⟩,
    live_spec _ ⟨x,y⟩,List.mem_append]

theorem agree (n t : Nat) (ok : compareFrames (simulate initial t)
    (simulate ships t) (simulate core t) n = true)
    (j : Nat) (lo : t ≤ j) (hi : j < t+n) : actual j = prediction j := by
  induction n generalizing t with
  | zero => omega
  | succ n ih =>
    rw [compareFrames,Bool.and_eq_true] at ok
    by_cases eq : j = t
    · subst j
      rw [actual,prediction,← simCorrect,← simCorrect,← simCorrect,
        sameLive_sound (simND _ _) ok.1,join]
    exact ih (t+1) ok.2 (by omega) (by omega)

theorem before (t : Nat) (ht : t < 110) : actual t = prediction t :=
  agree 110 0 (by native_decide) t (by omega) ht

def real := simulate initial 110
def expected := distinct (simulate ships 110 ++ simulate core 110)
def born : P := ⟨31,87⟩
def lost : P := ⟨32,87⟩

theorem target : prediction 110 = live expected := by
  rw [expected,live_distinct,join,simCorrect,simCorrect]
  rfl

theorem evidence : real.length = 4173 ∧ expected.length = 4173 ∧
    live real born.x born.y = true ∧ live expected born.x born.y = false ∧
    live real lost.x lost.y = false ∧ live expected lost.x lost.y = true ∧
    sameLive real (born :: expected.filter (fun p => p != lost)) = true := by native_decide

theorem equalCensus : Population (actual 110) 4173 ∧ Population (prediction 110) 4173 := by
  rw [actual,← simCorrect,target]
  exact ⟨⟨real,simND _ _,evidence.1,live_spec _⟩,
    ⟨expected,distinctND _,evidence.2.1,live_spec _⟩⟩

theorem twoErrors (p : P) :
    actual 110 p.x p.y ≠ prediction 110 p.x p.y ↔ p = born ∨ p = lost := by
  obtain ⟨_,_,r1,e1,r2,e2,swap⟩ := evidence
  rw [actual,← simCorrect,target]
  change live real p.x p.y ≠ live expected p.x p.y ↔ _
  by_cases u : p = born
  · subst p; simp [r1,e1]
  by_cases v : p = lost
  · subst p; simp [r2,e2]
  have eq : live real p.x p.y = live expected p.x p.y := by
    rw [real,sameLive_sound (simND _ _) swap,Bool.eq_iff_iff,live_spec _ p,live_spec _ p]
    simp [u,v]
  simp [u,v,eq]

theorem rejected : verifyFile source cert = false := by native_decide
end Swap
#print axioms Passing.allCells
#print axioms Passing.shared
#print axioms Passing.Swap.before
#print axioms Passing.Swap.twoErrors
#print axioms Passing.Swap.equalCensus
end Passing
