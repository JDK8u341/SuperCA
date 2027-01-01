import RunIndex
import Growth
set_option autoImplicit false
set_option maxHeartbeats 1800000
namespace ContactCases
open Space Region Region.Layer SuperCA

def source := include_str "../examples/contact.txt"
def tight := include_str "../examples/contact-tight.txt"
def small := include_str "../certificates/contact.scj"
def tightCert := include_str "../certificates/contact-tight.scj"
def aligned := include_str "../examples/contact-root.txt"
def wrong := include_str "../examples/contact-bad.txt"
def alignedCert := include_str "../certificates/contact-root.scj"
def wrongCert := include_str "../certificates/rejected/contact-bad.scj"

def model := Layer.program alignedCert
def w := model.body
def xs := Layer.root (cells aligned) model
def v : P := ⟨1,1⟩
def path : Path := ⟨⟨61,66⟩,⟨63,68⟩,2,v,0,true⟩
def cut : Cut := ⟨⟨0,0⟩,0,v,some path⟩
def a := top cut xs
def b := rest cut xs

theorem accepted : Layer.accepts aligned alignedCert = true := by native_decide
theorem smallAccepted : verifyFile source small = true ∧ verifyFile tight tightCert = true := by
  native_decide
theorem sound : Sound (cells aligned) (.layers model) := check_sound (Layer.accepted accepted)
theorem positive : Growth.Quadratic (live (cells aligned)) := Growth.certified sound.accepted
theorem smaller : Sound (cells source) ((parse small).getD default) := file_sound smallAccepted.1
theorem tighter : Sound (cells tight) ((parse tightCert).getD default) := file_sound smallAccepted.2

theorem checked : Layer.test w xs [cut] = true ∧ w.period = 4 ∧ model.w.start = 0 := by
  native_decide

theorem noConservativeTest : verifyFile aligned (alignedCert.replace "SCJ10" "SCP9") = false ∧
    verifyFile source (small.replace "SCJ10" "SCP9") = false ∧
    verifyFile tight (tightCert.replace "SCJ10" "SCP9") = false := by native_decide

theorem wrapAndWorks : run (live a) w.period = shift v (live a) ∧
    ∀ t : Nat, Works (run (live a) t) (run (live b) t) := by
  have h := checked.1
  rw [Layer.test,Bool.and_eq_true] at h
  exact compatible_sound (w := w) (c := cut) rfl (test_valid h.2) (solution rfl h.2) h.1

theorem independent (t : Nat) :
    run (live (cells aligned)) t = union (run (live a) t) (run (live b) t) := by
  have e : live xs = live (cells aligned) := by
    rw [xs,Layer.root,simCorrect,checked.2.2,run]
  rw [← e,cut_eq cut xs]
  exact Works.runEq wrapAndWorks.2 t

def p : P := ⟨62,66⟩
def q : P := ⟨60,64⟩

theorem active : live (simulate a 1) p.x p.y = true ∧
    live (simulate b 1) q.x q.y = true ∧ stable path w v q = true ∧
    path.ok w.c v = true := by native_decide

-- Both parts can be seen from the very same center at infinitely many
-- times. No later prefix makes the conservative test true for this split.
theorem touches (k : Nat) : ¬ Apart (run (live a) (1+8*k)) (run (live b) (1+8*k)) := by
  have hr : 1 < w.period := by rw [checked.2.1]; decide
  have h := checked.1
  rw [Layer.test,Bool.and_eq_true] at h
  have u := solution (xs := b) (cs := []) (w := w) rfl h.2
  have e := follow_at (cs := []) (xs := b) (test_valid h.2) (w := w) rfl active.2.2.2
    (by decide) hr rfl (stable_ready active.2.2.1) 0 (by decide) k
  simp only [show path.lead = 0 from rfl,show path.stride = 2 from rfl,Nat.zero_add] at e
  change relativeTo v 0 (atPhase w 1 0 b []) q.x q.y =
    relativeTo v (k*2) (atPhase w 1 (k*2) b []) q.x q.y at e
  rw [← u.board 1 hr 0,← u.board 1 hr (k*2),Nat.zero_mul,Nat.add_zero] at e
  have left := active.1
  have right := active.2.1
  rw [simCorrect] at left right
  simp only [relativeTo,v,scale,Int.natCast_zero,Int.add_zero,Int.mul_one] at e
  rw [right] at e
  rw [show 1+8*k = 1+k*2*w.period by rw [checked.2.1]; omega,period_run wrapAndWorks.1]
  intro sep
  let z : P := ⟨61+((k*2:Nat):Int),65+((k*2:Nat):Int)⟩
  rcases sep z with off|off
  · have dead := off 1 1 (by omega) (by omega)
    simp only [z,shift,scale,v,Int.mul_one] at dead
    unfold p at left
    rw [show 61+((k*2:Nat):Int)+1-((k*2:Nat):Int)=62 by omega,
        show 65+((k*2:Nat):Int)+1-((k*2:Nat):Int)=66 by omega,left] at dead
    contradiction
  · have dead := off (-1) (-1) (by omega) (by omega)
    simp only [z] at dead
    rw [show 61+((k*2:Nat):Int)+ -1=q.x+((k*2:Nat):Int) by unfold q; dsimp; omega,
        show 65+((k*2:Nat):Int)+ -1=q.y+((k*2:Nat):Int) by unfold q; dsimp; omega,← e] at dead
    contradiction

theorem noDelay (t : Nat) : ¬ ∀ k : Nat, Apart (run (live a) (t+k)) (run (live b) (t+k)) := by
  intro h
  have bad := h (1+7*t)
  rw [show t+(1+7*t) = 1+8*t by omega] at bad
  exact touches t bad

#print axioms ContactCases.independent
#print axioms ContactCases.noDelay
end ContactCases
