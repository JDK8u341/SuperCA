import Unified
set_option autoImplicit false
open SuperCA Region Space

namespace OneMover
def source := include_str "../examples/outside-1.txt"
def cert := include_str "../certificates/outside-1.scl"
def seed := cells source
def model := (parse cert).getD default

theorem ok : verifyFile source cert = true := by native_decide
theorem valid : Sound seed model := file_sound ok
theorem atMax : Population (run (live seed) (2^64-1))
    85070591730234616004194232410763690226 := by
  have h : population seed (2^64-1) model = 85070591730234616004194232410763690226 := by native_decide
  rw [← h]
  exact valid.size _

-- The body is right. Falsifying the velocity or omitting the cut is invalid.
def wrong := cert.replace "145 1 1" "145 0 0"
def missing := include_str "../certificates/spacefiller2.scr"
theorem rejected : verifyFile source wrong = false ∧
    verifyFile source missing = false := by native_decide

def proposals := ["malformed",wrong,missing,cert]
theorem found : ∃ w, SuperCA.compile? source proposals = some w ∧ Sound seed w := by
  have h : (SuperCA.compile? source proposals).isSome = true := by native_decide
  cases e : SuperCA.compile? source proposals with
  | none => simp [e] at h
  | some w => exact ⟨w,rfl,SuperCA.compile_sound e⟩

#print axioms OneMover.atMax
#print axioms OneMover.found
end OneMover

namespace FourMovers
def source := include_str "../examples/outside-4.txt"
def cert := include_str "../certificates/outside-4.scl"
def seed := cells source
def model := (parse cert).getD default
theorem ok : verifyFile source cert = true := by native_decide
theorem valid : Sound seed model := file_sound ok
theorem atMax : Population (run (live seed) (2^64-1))
    85070591730234616004194232410763690241 := by
  have h : population seed (2^64-1) model = 85070591730234616004194232410763690241 := by native_decide
  rw [← h]
  exact valid.size _
#print axioms FourMovers.atMax
end FourMovers
