-- If a complete chart must lie strictly above each of two others at
-- all sufficiently late times, the projected velocity of each of its
-- rays dominates every ray on the other side. A moving wall does not
-- relax this necessary condition.
import Rays
set_option autoImplicit false
set_option maxHeartbeats 1800000
namespace Region.Mosaic
open Space Layer

def First (a b c : Board) :=
  ∃ (h : P) (T : Nat), ∀ t : Nat, T ≤ t →
    Separated h (run a t) (run b t) ∧ Separated h (run a t) (run c t)

theorem compareRays {a b : Board} {p : Nat} {h : P} {T : Nat} (hp : 0 < p)
    (sep : ∀ t : Nat, T ≤ t → Separated h (run a t) (run b t))
    {u v : P} (ra : RayAt a p u) (rb : RayAt b p v) :
    proj h v ≤ proj h u ∧ h ≠ ⟨0,0⟩ := by
  obtain ⟨q,hq⟩ := ra
  obtain ⟨z,hz⟩ := rb
  have big (n : Nat) (hn : T ≤ n) :
      proj h z+n*proj h v+2*one h < proj h q+n*proj h u := by
    have e := sep (n*p) (by have := Nat.le_mul_of_pos_right n hp; omega) _ _ (hq n) (hz n)
    simpa only [proj_tip] using e
  constructor
  · by_cases good : proj h v ≤ proj h u
    · exact good
    obtain ⟨k,bound⟩ := Corridor.eventually (proj h z+2*one h) (proj h v-proj h u) (proj h q)
      (by omega)
    have r := bound (k+T) (by omega)
    rw [Int.mul_sub] at r
    have := big (k+T) (by omega)
    omega
  · intro zero
    have e := big T (Nat.le_refl T)
    simp [zero,proj,one] at e

theorem blocked {x y : Int} {p : Nat} (hx : x ≠ 0) (hy : y ≠ 0) (hp : 0 < p)
    {a b c : Board} (u : Wings a p x y) (v : Wings b p x (-y))
    (w : Wings c p (-x) y) : ¬First a b c := by
  rintro ⟨h,T,sep⟩
  have ab := fun t ht => (sep t ht).1
  have ac := fun t ht => (sep t ht).2
  obtain ⟨left,nz⟩ := compareRays hp ab u.fixed v.along
  have right := (compareRays hp ab u.along v.fixed).1
  have low := (compareRays hp ab u.edge v.fixed).1
  have high := (compareRays hp ac u.fixed w.edge).1
  simp only [proj,Int.mul_zero,Int.add_zero,Int.mul_neg] at left right low high
  have eq : h.x*(2*x) = 2*(h.x*x) := by grind
  have sx := (Int.mul_eq_zero.mp (show h.x*x = 0 by omega)).resolve_right hx
  have sy := (Int.mul_eq_zero.mp (show h.y*y = 0 by omega)).resolve_right hy
  exact nz (P.ext sx sy)

def NoFirst (a b c d : Board) :=
  (¬First a b c) ∧ (¬First b a d) ∧ (¬First c d a) ∧ (¬First d c b)

-- Test a generic pair of orthogonal reflections of three ray speeds.
def fourTest (xs : List P) (x y : Int) : Chain → Bool
  | .join (.join (.last a) u (.last b)) w (.join (.last c) v (.last d)) =>
    let r := Layer.top w.cut xs
    let s := Layer.rest w.cut xs
    tips (Layer.top u.cut r) a.c x y && tips (Layer.rest u.cut r) b.c x (-y) &&
    tips (Layer.top v.cut s) c.c (-x) y && tips (Layer.rest v.cut s) d.c (-x) (-y)
  | _ => false

def Quartet (b : Board) :=
  ∃ a d f g : Board, NoFirst a d f g ∧ ∀ t : Nat, run b t =
    union (union (run a t) (run d t)) (union (run f t) (run g t))

theorem quartet {z : Pack} {xs : List P} (ok : verify xs z = true)
    {x y : Int} (hx : x ≠ 0) (hy : y ≠ 0)
    (test4 : fourTest (root xs z) x y z.body = true) :
    Quartet (run (live xs) z.start) := by
  have hp := (verified ok).hp
  rw [verify] at ok
  unfold fourTest at test4
  split at test4
  all_goals try contradiction
  rename_i a u b w c v d e
  rw [e] at ok
  simp only [test,Bool.and_eq_true,decide_eq_true_eq] at ok
  simp only [Bool.and_eq_true] at test4
  have ra := wings ok.1.2.1.2 test4.1.1.1
  have rb := wings ok.1.2.2 test4.1.1.2
  have rc := wings ok.2.1.2 test4.1.2
  have rd := wings ok.2.2 test4.2
  rw [← Blocks.simCorrect,← root]
  let right := Layer.top w.cut (root xs z)
  let left := Layer.rest w.cut (root xs z)
  refine ⟨live (Layer.top u.cut right),live (Layer.rest u.cut right),
    live (Layer.top v.cut left),live (Layer.rest v.cut left),?_,?_⟩
  · refine ⟨blocked hx hy hp ra rb rc,?_,?_,?_⟩
    · exact blocked hx (by omega) hp rb (by simpa using ra) rd
    · exact blocked (by omega) hy hp rc rd (by simpa using ra)
    · exact blocked (by omega) (by omega) hp rd (by simpa using rc) (by simpa using rb)
  · have aOK := leaf_ok ok.1.2.1.2
    have bOK := leaf_ok ok.1.2.2
    have cOK := leaf_ok ok.2.1.2
    have dOK := leaf_ok ok.2.2
    have high := separated ok.1.2.1.1 aOK bOK
    have low := separated ok.2.1.1 cOK dOK
    have main := separated ok.1.1
      (solution (cs := .join (.last a) u (.last b)) (gs := [w.above]) (xs := right) (p := z.period)
        (by simp only [test,Bool.and_eq_true,decide_eq_true_eq]; exact ok.1.2))
      (solution (cs := .join (.last c) v (.last d)) (gs := [w.below]) (xs := left) (p := z.period)
        (by simp only [test,Bool.and_eq_true,decide_eq_true_eq]; exact ok.2))
    intro t
    rw [Layer.cut_eq w.cut (root xs z),union_run main]
    change union (run (live right) t) (run (live left) t) = _
    rw [Layer.cut_eq u.cut right,Layer.cut_eq v.cut left,union_run high,union_run low]

#print axioms Region.Mosaic.blocked
#print axioms Region.Mosaic.quartet
end Region.Mosaic
