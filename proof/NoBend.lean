-- A bent band uses a central speed of zero. Every positive quadratic
-- coefficient forces at least one point to recur at the same position.
import QuadraticTile
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace Region.Corridor
open Band Road Space Layer

theorem still {r : Road} {x : Int} (c : Bend.central r = true)
    (h : 0 < (Band.linear x r).2) : Path r x 0 := by
  cases r with
  | last => contradiction
  | gap v a e tail =>
    cases tail with
    | last => contradiction
    | gap w b f tl =>
      cases tl with
      | gap => contradiction
      | last u =>
        simp only [Bend.central,decide_eq_true_eq] at c
        obtain ⟨_,rfl,_⟩ := c
        intro n
        simp only [Band.linear,speed] at h
        simp only [inv,speed]
        by_cases h₁ : x < a
        · simp only [h₁,↓reduceIte] at h; contradiction
        simp only [h₁,↓reduceIte]
        by_cases h₂ : x < a+(0-v)
        · simp only [h₂,↓reduceIte]; exact (endpoints v 0 a e x n).2
        simp only [h₂,↓reduceIte]
        simp only [h₁,h₂,↓reduceIte] at h
        by_cases h₃ : x < a+(0-v)+e
        · simp only [h₃,↓reduceIte] at h; contradiction
        simp only [h₃,↓reduceIte]
        by_cases h₄ : x < b
        · simp only [h₃,h₄,↓reduceIte] at h; contradiction
        simp only [h₄,↓reduceIte]
        by_cases h₅ : x < b+(u-0)
        · simp only [h₅,↓reduceIte]; exact (endpoints 0 u b f x n).1
        simp only [h₃,h₄,h₅,↓reduceIte] at h
        by_cases h₆ : x < b+(u-0)+f <;> simp only [h₆,↓reduceIte] at h <;> contradiction

theorem recurring {m : Model} {xs : List P} (hm : m.ok = true)
    (central : Bend.central m.plan.vert = true) (h : 0 < (Band.total m xs).second) :
    ∃ q : P, ∀ n : Nat, q ∈ Band.expand m xs n := by
  obtain ⟨q,hq,whereQ⟩ := growing h
  refine ⟨q,?_⟩
  intro n
  rcases whereQ with a|b
  · have hx := (leftPaths (facts (Bool.and_eq_true_iff.mp hm).2).2.2.2.1 a.2.1).1
    simpa only [Int.mul_zero,slide_zero] using outerPoints hq a hx (still central a.2.2) n
  · have hy : (m.grid.tile q).2 + (n:Int)*0 ∈ m.plan.vert.inv n (m.grid.tile q).2 :=
      still central b.2.2 n
    simpa only [Int.sub_self,Int.zero_mul,Int.mul_zero,Int.add_zero,slide_zero] using
      slabPoints (m := m) hq b.1 b.2.1 n n (Nat.le_refl _) hy

theorem familyOrbit {M : Type} [Family.Scheme M] {b : Board} {w : Family.Spec M}
    (v : Family.Checked b w) :
    Family.Scheme.ok w.model = true ∧ 0 < w.period ∧ ∃ xs : List P,
      0 < (Family.Scheme.total w.model xs).second ∧ ∀ n : Nat,
      run b (w.start+n*w.period) = Family.Scheme.draw w.model (live xs) n := by
  obtain ⟨root,eq,test⟩ := v
  have info := Family.tailFacts test
  obtain ⟨e,g,_⟩ := info.row 0 info.pos
  refine ⟨info.good,info.pos,simulate root 0,by rw [e]; exact g,?_⟩
  intro n
  rw [run_add,eq,Family.run_picture info,Family.picture,Nat.mul_mod_left,
    Nat.mul_div_cancel _ info.pos,simCorrect]

theorem noBend {b : Board} (away : Vacates b) (w : Bend.Spec) :
    ¬Family.Checked b w := by
  intro ok
  obtain ⟨good,pos,xs,g,e⟩ := familyOrbit ok
  change w.model.ok = true at good
  change 0 < (Band.total w.model.flat (Bend.straight w.model.warp xs)).second at g
  have data := good
  rw [Bend.Scheme.ok,Bool.and_eq_true,Bool.and_eq_true] at data
  have flat := Bend.flat_ok good
  obtain ⟨q,hq⟩ := recurring flat data.2 g
  obtain ⟨t,absent⟩ := away (Bend.undo w.model.warp q)
  apply absent (w.start+t*w.period) (by have := Nat.le_mul_of_pos_right t pos; omega)
  rw [e]
  change onCell (Bend.decode w.model xs t) _
  rw [← Bend.undo_decode good,onCell,Bend.invert]
  simp only [show (⟨(Bend.undo w.model.warp q).x,(Bend.undo w.model.warp q).y⟩ : P) =
      Bend.undo w.model.warp q from rfl,Bend.turn_undo data.1.1]
  exact (live_spec _ (Band.basePoint w.model.flat t q)).mpr ((Band.mem_expand flat _ _ _).mp (hq t))

#print axioms Region.Corridor.noBend
end Region.Corridor
