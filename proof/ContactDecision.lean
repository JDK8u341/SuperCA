-- Completeness for a proposed finite component, motion vector and
-- certified remainder. The reference construction has no search caps.
import Contact
import PathDecision
set_option autoImplicit false
set_option maxHeartbeats 1800000
namespace Region.Layer
open Space

theorem local_complete {xs : List P} {b : Board} (h : Works (live xs) b)
    (p : P) (mem : p ∈ xs) : localRule p (live xs) b = true := by
  rw [localRule,Bool.and_eq_true,Bool.not_eq_true',List.all_eq_true]
  refine ⟨h.disjoint p ((live_spec _ _).mpr mem),fun q _ => ?_⟩
  rw [beq_iff_eq,h.stepEq]
  rfl

theorem relative_works {v : P} {n : Nat} {a b : Board}
    (ok : Works (shift (scale n v) a) b) : Works a (relativeTo v n b) := by
  have h := ok.translate ⟨-(scale n v).x,-(scale n v).y⟩
  have eq : shift ⟨-(scale n v).x,-(scale n v).y⟩ (shift (scale n v) a) = a := by
    funext i j
    simp [shift]
  rw [eq] at h
  have back : shift ⟨-(scale n v).x,-(scale n v).y⟩ b = relativeTo v n b := by
    funext i j
    simp [shift,relativeTo]
  exact back ▸ h

theorem contact_iff {w : Spec} (hc : valid w.c = true) (zero : w.start = 0)
    {s : Path} {v : P} {a b : List P} {cs : List Cut} (hp : 0 < w.period)
    (other : ∀ r : Nat, r < w.period → ∀ n : Nat,
      run (live b) (r+n*w.period) = atPhase w r n b cs)
    (hs : s.ok w.c v = true)
    (ready : ∀ q ∈ neighborhood a w.period, Ready s w.c v q) :
    contact s v w a b cs = true ↔
      run (live a) w.period = shift v (live a) ∧
        ∀ t : Nat, Works (run (live a) t) (run (live b) t) := by
  refine ⟨contact_sound hc zero hp other,?_⟩
  rintro ⟨wrap,good⟩
  simp only [contact,Bool.and_eq_true,List.all_eq_true,List.mem_range,connects_iff,live_map]
  refine ⟨⟨hs,wrap⟩,fun r hr => ?_⟩
  simp only [compatiblePhase,captured zero hr,Bool.and_eq_true,List.all_eq_true]
  constructor
  · intro p h q hq
    have lockedAll := ready q
      (List.mem_flatMap.mpr ⟨r,List.mem_range.mpr hr,List.mem_flatMap.mpr ⟨p,h,hq⟩⟩)
    simpa only [stable,List.all_eq_true,List.mem_range,Bool.and_eq_true,Ready,Locked] using lockedAll
  · intro n _ p h
    have ok := good (r+n*w.period)
    rw [other r hr n,period_run wrap,← simCorrect] at ok
    exact local_complete (relative_works ok) p h

-- The exact target property is equality on the whole board at every
-- generation together with disjoint live cells (for additive counts).
def Superposes (a b : Board) : Prop :=
  (∀ t : Nat, run (union a b) t = union (run a t) (run b t)) ∧
  ∀ t : Nat, ∀ p : P, run a t p.x p.y = true → run b t p.x p.y = false

theorem works_iff (a b : Board) :
    (∀ t : Nat, Works (run a t) (run b t)) ↔ Superposes a b := by
  refine ⟨fun h => ⟨Works.runEq h,fun t => (h t).disjoint⟩,?_⟩
  rintro ⟨eq,noOverlap⟩ t
  refine ⟨noOverlap t,?_⟩
  rw [← eq t]
  exact eq (t+1)

def contactPath (c : Chart) (v lo hi : P) (qs : List P) : Path :=
  { derive c v lo hi qs with contact := true }

theorem decide_contact {w : Spec} (hc : valid w.c = true) (zero : w.start = 0)
    {v lo hi : P} {a b : List P} {cs : List Cut} (hp : 0 < w.period)
    (other : ∀ r : Nat, r < w.period → ∀ n : Nat,
      run (live b) (r+n*w.period) = atPhase w r n b cs) :
    contact (contactPath w.c v lo hi (neighborhood a w.period)) v w a b cs = true ↔
      run (live a) w.period = shift v (live a) ∧ Superposes (live a) (live b) := by
  rw [← works_iff]
  exact contact_iff hc zero hp other (derive_ok hc v lo hi (neighborhood a w.period))
    (fun _ h => derive_ready hc v lo hi h)

#print axioms Region.Layer.contact_iff
#print axioms Region.Layer.decide_contact
end Region.Layer
