-- No conservatism in the all-cycles separation test for two specified
-- groups. A failure means that a Moore neighbourhood can see both.
import Fleet
import PathDecision
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace SuperCA.Fleet
open Region Region.Layer Space

theorem translated_on {a : Part} {p : P} (h : p ∈ a.cells) (n : Nat) :
    part a n (add p (scale n a.delta)).x (add p (scale n a.delta)).y = true := by
  simpa [part,shift,add] using (live_spec _ p).mpr h

theorem avoids_iff (a b : Part) :
    avoids a b = true ↔ ∀ n : Nat, Apart (part a n) (part b n) := by
  refine ⟨fun h n => apart_pair h n,fun sep => ?_⟩
  simp only [avoids,List.all_eq_true,clear,Bool.or_eq_true,Bool.not_eq_true']
  intro p hp q hq
  right
  intro s hs
  cases e : meet s a.delta q b.delta with
  | false => rfl
  | true =>
    obtain ⟨n,hit⟩ := (meet_iff _ _ _ _).mp e
    have d := near_bounds hs
    have hx : (add p (scale n a.delta)).x-2 ≤ (add q (scale n b.delta)).x ∧
        (add q (scale n b.delta)).x ≤ (add p (scale n a.delta)).x+2 := by
      rw [← hit]
      simp only [add,sub] at d ⊢
      omega
    have hy : (add p (scale n a.delta)).y-2 ≤ (add q (scale n b.delta)).y ∧
        (add q (scale n b.delta)).y ≤ (add p (scale n a.delta)).y+2 := by
      rw [← hit]
      simp only [add,sub] at d ⊢
      omega
    have off := Region.Layer.disjoint (q := add q (scale n b.delta)) (sep n)
      (translated_on hp n) hx hy
    rw [translated_on hq n] at off
    contradiction

#print axioms SuperCA.Fleet.avoids_iff
end SuperCA.Fleet
