import Retract
set_option autoImplicit false
set_option maxHeartbeats 1800000
namespace Region.Corridor
open Band Road Space Layer

theorem noFlat {m : Model} {xs : List P} {o : P} (hm : m.ok = true)
    (mirror : Reflected m xs o) (growth : 0 < (Band.total m xs).second)
    (away : EmptyLater m xs) : False := by
  obtain ⟨p,hp,lo,hi,k,z,hz⟩ := mustMiddle hm mirror growth
  have ha := (facts (Bool.and_eq_true_iff.mp hm).2).1
  have hg := (Bool.and_eq_true_iff.mp hm).1
  obtain ⟨b,large⟩ := eventually (m.grid.tile (sub o p)).1 m.plan.a
    (boundary m.plan.left) (by omega)
  let j := b+k
  obtain ⟨y,hy⟩ := older hz j (by unfold j; omega)
  let q := m.grid.slide (sub o p) (j*m.plan.a) (-(y-(m.grid.tile p).2))
  apply noNegativeRay hm away q
  · unfold q
    rw [slide_tile hg]
    exact Int.le_of_lt (large j (by unfold j; omega))
  · refine ⟨j,?_⟩
    intro n hn
    have e := mirror n _ (slabPoints (m := m) hp lo hi n j hn hy)
    rw [reverseSlide] at e
    unfold q
    rw [slide_add,Int.add_zero,show (j:Int)*m.plan.a+ -(n*m.plan.a) =
        -(((n:Int)-j)*m.plan.a) by grind]
    exact e

theorem noBand {b : Board} {o : P} (pair : Paired b o) (away : Vacates b)
    (w : Band.Spec) : ¬Band.Checked b w := by
  rintro ⟨root,hr,v⟩
  have info := Band.tailFacts v
  have good := info.good
  have pos := info.pos
  let xs := simulate root 0
  have repr (n : Nat) (p : P) :
      onCell (run b (w.start+n*w.period)) p ↔ p ∈ Band.expand w.model xs n := by
    rw [run_add,hr,Band.run_picture info,Band.mem_expand good]
    simp only [onCell,Band.picture,Nat.mul_mod_left,Nat.mul_div_cancel _ pos]
    rw [← simCorrect]
    exact live_spec _ (basePoint w.model n p)
  apply noFlat (xs := xs) (o := o) good
  · intro n p hit
    exact (repr n _).mp (pair_run pair _ p ((repr n p).mpr hit))
  · obtain ⟨e,g,_⟩ := info.row 0 pos
    unfold xs
    rwa [e]
  · intro p
    obtain ⟨t,far⟩ := away p
    refine ⟨t,?_⟩
    intro n hn hit
    exact far _ (by have := Nat.le_mul_of_pos_right n pos; omega) ((repr n _).mpr hit)

theorem noFamily {b : Board} {o : P} (pair : Paired b o) (away : Vacates b)
    (w : Extension.Spec) (seed : List P) (e : b = live seed) :
    Family.verify seed w ≠ true := by
  subst b
  obtain ⟨m,t,ws⟩ := w
  cases m with
  | bent s =>
    intro h
    apply noBend away ⟨s,t,ws⟩
    apply Family.checked
    rw [← Extension.verifyBend]
    exact h
  | fork s =>
    intro h
    apply noFork pair ⟨s,t,ws⟩
    apply Family.checked
    rw [← Extension.verifyFork]
    exact h

#print axioms Region.Corridor.noBand
#print axioms Region.Corridor.noFamily
end Region.Corridor
