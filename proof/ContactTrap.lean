-- Move a glider a single cell closer. There is never a duplicate live
-- point in the proposed overlay, but a new birth appears in cycle two.
import ContactCases
set_option autoImplicit false
set_option maxHeartbeats 1700000
namespace ContactCases.Trap
open Space Region Region.Layer SuperCA

def seed := cells wrong
def rule : Path := ⟨⟨61,65⟩,⟨63,67⟩,2,v,0,true⟩
def selector : Cut := ⟨⟨0,0⟩,0,v,some rule⟩
def left := top selector seed
def right := rest selector seed
def predicted (t : Nat) := union (run (live left) t) (run (live right) t)

theorem actualMotion :
    Region.verify right w = true ∧ rule.ok w.c v = true ∧
    connects left (left.map (fun p => add p v)) w.period = true ∧
    ((List.range w.period).all fun r =>
      (simulate left r).all (trace rule v w r right [])) = true ∧
    (right.length = 1537 ∧ left.length = 5) := by native_decide

theorem noOverlap (t : Nat) : ∀ z : P, run (live left) t z.x z.y = true →
    run (live right) t z.x z.y = false := by
  obtain ⟨yes,hc,ca,empty,_⟩ := actualMotion
  have u := solution (w := w) (xs := right) (cs := []) rfl yes
  have wrap := connected ca
  rw [live_map] at wrap
  let r := t%w.period
  let n := t/w.period
  have hr : r < w.period := Nat.mod_lt _ u.hp
  have eq : t = r+n*w.period := by
    unfold r n
    rw [Nat.mul_comm,Nat.add_comm,Nat.div_add_mod]
  rw [eq,u.board r hr n,period_run wrap,← simCorrect]
  intro z hz
  let y := sub z (scale n v)
  have mem := (live_spec (simulate left r) y).mp hz
  simp only [List.all_eq_true,List.mem_range] at empty
  have h := trace_sound (Region.verified yes).chart rfl hc hr (empty r hr y mem) n
  rw [show add y (scale n v) = z by ext <;> simp [y,add,sub]] at h
  exact h

def pair (t : Nat) := simulate left t ++ simulate right t
theorem finite : (List.range 6).all (fun t => sameLive (simulate seed t) (pair t)) = true := by
  native_decide

theorem everyCell (t : Nat) (h : t < 6) : run (live seed) t = predicted t := by
  have eq := sameLive_sound (simND seed t) (List.all_eq_true.mp finite t (List.mem_range.mpr h))
  unfold predicted
  rw [← simCorrect,← simCorrect,← simCorrect,eq]
  funext x y
  rw [Bool.eq_iff_iff,union,Bool.or_eq_true,live_spec _ ⟨x,y⟩,live_spec _ ⟨x,y⟩,
    live_spec _ ⟨x,y⟩,pair,List.mem_append]

theorem extraCell : run (live seed) 6 62 65 = true ∧ predicted 6 62 65 = false := by
  unfold predicted
  rw [← simCorrect,← simCorrect,← simCorrect]
  native_decide

theorem sixth : Population (run (live seed) 6) 1771 ∧ Population (predicted 6) 1770 := by
  constructor
  · rw [← simCorrect]
    exact ⟨_,simND _ _,by native_decide,live_spec _⟩
  · unfold predicted
    rw [← simCorrect,← simCorrect]
    refine ⟨distinct (pair 6),distinctND _,by native_decide,fun p => ?_⟩
    rw [union,Bool.or_eq_true,live_spec,live_spec,mem_distinct,pair,List.mem_append]

theorem rejects : verifyFile wrong wrongCert = false ∧
    contact rule v w left right [] = false := by native_decide

theorem breaks : step (predicted 5) 62 65 = true ∧ predicted 6 62 65 = false := by
  rw [← everyCell 5 (by decide)]
  exact extraCell

#print axioms noOverlap
#print axioms everyCell
#print axioms breaks
#print axioms rejects
end ContactCases.Trap
