-- No search limits enter this statement. It quantifies over the typed
-- candidates accepted by the five pre-mosaic quadratic verifiers, and
-- even over degenerate one-leaf mosaics constructed without the parser.
import NoBand
import OpenWall
import Unified
set_option autoImplicit false
namespace Region.Corridor
open Space

def Many (w : SuperCA.Program) : Prop :=
  ∃ (z : Mosaic.Pack) (a : Mosaic.Chain) (d : Mosaic.Wall) (cs : Mosaic.Chain),
    w = .mosaic z ∧ z.body = .join a d cs

theorem leafChart {xs : List P} {z : Mosaic.Pack} {a : Spec}
    (v : Mosaic.verify xs z = true) (single : z.body = .last a) :
    HasChart (live xs) := by
  rw [Mosaic.verify,single] at v
  simp only [Mosaic.test,Mosaic.leaf,Bool.and_eq_true,beq_iff_eq] at v
  have valid := Region.verified v.1.2
  refine ⟨a.c,a.period,z.start,dictionary (ph (Mosaic.root xs z) a),valid.chart,valid.positive,?_⟩
  intro s
  have eq := all_future valid s
  rw [v.1.1.1,Nat.zero_add,Mosaic.root,Blocks.simCorrect] at eq
  rw [run_add]
  exact eq

theorem force {xs : List P} {o h : P} (sym : Paired (live xs) o)
    (g : Opens (live xs) h) (l : Rich (live xs) h) (r : Rich (live xs) (opposite h))
    (w : SuperCA.Program) (u : SuperCA.check xs w = true) : Many w := by
  obtain ⟨nc,nl⟩ := excludes g l r
  cases w with
  | chart a =>
    have v := Region.verified (seed := xs) (w := a) u
    exact False.elim (nc ⟨a.c,a.period,a.start,dictionary (ph xs a),v.chart,v.positive,all_future v⟩)
  | layers a => exact False.elim (nl a u)
  | band c => exact False.elim (noBand sym (vacates g) c (Band.checked u))
  | family c => exact False.elim (noFamily sym (vacates g) c xs rfl u)
  | mosaic z =>
    cases e : z.body with
    | last a => exact False.elim (nc (leafChart u e))
    | join a d cs => exact ⟨z,a,d,cs,rfl,e⟩

theorem necessary {xs : List P} {o : P} {z : Mosaic.Pack} (sym : Paired (live xs) o)
    (ok : Mosaic.verify xs z = true) {a : Mosaic.Chain} {d : Mosaic.Wall} {cs : Mosaic.Chain}
    (split : z.body = .join a d cs) (up : 0 < d.hi) (down : d.lo < 0) :
    SuperCA.Sound xs (.mosaic z) ∧
    ∀ w : SuperCA.Program, SuperCA.check xs w = true → Many w := by
  have v := Mosaic.two ok split up down
  exact ⟨SuperCA.check_sound ok,force sym (Mosaic.opens v) (Mosaic.rich v).1 (Mosaic.rich v).2⟩

#print axioms Region.Corridor.necessary
end Region.Corridor
