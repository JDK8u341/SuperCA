-- End-to-end tests of discovery and replay. Only seed and budget are
-- passed to the search. The target time and count are assertions.
import MeetingSearch
import MeetingGrowth
import MeetingIndex
import Beyond
set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace MeetingCases
open Region Space SuperCA.Meeting

def solved (xs : List P) (budget t expected : Nat) : Bool :=
  match Search.solve xs budget with
  | none => false
  | some w =>
    let x := job xs w
    let first := w.chart.start + x.m*x.p
    first ≤ t && t < first+x.len*x.p && (load xs w 255 t).2 == expected

theorem result {xs : List P} {budget t n : Nat} (h : solved xs budget t n = true) :
    (∃ w, Search.solve xs budget = some w ∧ Sound xs w) ∧
    SuperCA.Growth.Quadratic (live xs) ∧ Population (run (live xs) t) n := by
  unfold solved at h
  cases e : Search.solve xs budget with
  | none => simp [e] at h
  | some w =>
    have ok := Search.sound e
    simp only [e,Bool.and_eq_true,beq_iff_eq] at h
    exact ⟨⟨w,rfl,ok⟩,quadratic ok.accepted,h.2 ▸ (load_sound ok.accepted 255 t).2⟩

def source := include_str "../examples/overtake-bad.txt"
def cert := include_str "../certificates/recovered.scx"
def wrong := include_str "../certificates/rejected/overtake-bad.scj"

theorem replay : verifyFile source cert = true := by native_decide
theorem wrongFormat : verifyFile source wrong = false := by native_decide
theorem tooShort : verifyFile source (cert.replace "SCX11 13 3" "SCX11 13 1") = false := by
  native_decide
theorem tooLate : verifyFile source (cert.replace "SCX11 13 3" "SCX11 14 3") = false := by
  native_decide
theorem wrongSpeed :
    verifyFile source (cert.replace "-1 -2 2 0" "-1 -2 1 0") = false := by native_decide

theorem small : solved (cells source) 64 113 4359 = true := by native_decide
theorem delayed : solved (Beyond.sparse 4034) 64 16249 66137755 = true := by native_decide
theorem huge : solved Beyond.initial 64 (2^64) 85070591730234616022640976484473241871 = true :=
  by native_decide

def googolSeed := simulate (Beyond.sparse (10^100/4-28)) 1
theorem hundred : solved googolSeed 64 (10^100)
    (25*10^198+85*10^99+271) = true := by native_decide

theorem arbitraryTime : ∃ w, Search.solve Beyond.initial 64 = some w ∧
    ∀ t : Nat, run (live Beyond.initial) t = board Beyond.initial t w ∧
      Population (run (live Beyond.initial) t) (population Beyond.initial t w) := by
  obtain ⟨w,h,ok⟩ := (result huge).1
  exact ⟨w,h,fun t => ⟨ok.full t,ok.size t⟩⟩

theorem atGoogol : Population (run (live googolSeed) (10^100))
    (25*10^198+85*10^99+271) := (result hundred).2.2

#print axioms MeetingCases.result
#print axioms MeetingCases.arbitraryTime
#print axioms MeetingCases.atGoogol
end MeetingCases
