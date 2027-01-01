import Chunks
set_option autoImplicit false
set_option maxHeartbeats 1800000
namespace Region.Family
open Space

-- Interface for any finite geometric description whose transition
-- maps reduce to the preceding cycle. Its census and inclusion test
-- have to be justified independently of the proposed formula.
class Scheme (M : Type) where
  ok : M → Bool
  draw : M → Board → Nat → Board
  total : M → List P → Poly
  subsetTest : M → Nat → List P → List P → Bool
  counts {m : M} (hm : ok m = true) {xs : List P} (nd : xs.Nodup) (n : Nat) :
    Population (draw m (live xs) n) ((total m xs).eval n)
  subset_sound {m : M} (hm : ok m = true) {n : Nat} {xs target : List P}
    (nd : xs.Nodup) (len : (total m target).eval n = xs.length)
    (h : subsetTest m n xs target = true) : live xs = draw m (live target) n
  propagate {m : M} (hm : ok m = true) {period : Nat} (hp : 0 < period)
    {f : Nat → Board} (h : ∀ r : Nat, r < period →
      step (draw m (f (r%period)) (r/period)) =
      draw m (f ((r+1)%period)) ((r+1)/period)) (t : Nat) :
      step (draw m (f (t%period)) (t/period)) =
      draw m (f ((t+1)%period)) ((t+1)/period)
open Scheme

structure Spec (M : Type) where
  model : M
  start : Nat
  weights : List Poly
  deriving Repr,Inhabited

variable {M : Type}
def Spec.period (w : Spec M) := w.weights.length
def Spec.coef (w : Spec M) (r : Nat) := w.weights[r]?.getD default

variable [Scheme M]

def picture (m : M) (period : Nat) (f : Nat → Board) (s : Nat) :=
  draw m (f (s%period)) (s/period)

def decode (m : M) (xs : List P) (n : Nat) := draw m (live xs) n

def validRow (m : M) (xs : List P) (a : Poly) : Bool :=
  (0 < a.second) && (Scheme.total m xs == a) && (a.base == xs.length) && subsetTest m 0 xs xs

def endTest (m : M) (root xs : List P) : Bool :=
  ((Scheme.total m root).eval 1 == xs.length) && subsetTest m 1 xs root

def sweep (m : M) (root xs : List P) : List Poly → Bool
  | [] => endTest m root xs
  | a::as => if validRow m xs a then sweep m root (sparseStep xs) as else false

def verifyTail (w : Spec M) (root : List P) :=
  (Scheme.ok w.model) && (0 < w.period) &&
    sweep w.model (distinct root) (distinct root) w.weights

def verify (seed : List P) (w : Spec M) :=
  verifyTail w (march (distinct seed) w.start)

-- The root may be reached either with one verified run or with a chain
-- of separately checked replay segments. It is never an unchecked input.
def Checked (b : Board) (w : Spec M) :=
  ∃ root : List P, run b w.start = live root ∧ verifyTail w root = true

theorem checked {seed : List P} {w : Spec M} (ok : verify seed w = true) :
    Checked (live seed) w := by
  refine ⟨march (distinct seed) w.start,?_,ok⟩
  have h := march_eq seed 0 w.start
  rw [Nat.zero_add,simulate] at h
  rw [h,simCorrect]

theorem sweep_spec {m : M} {root xs : List P} (s : Nat) (ws : List Poly)
    (ok : sweep m root (simulate xs s) ws = true) :
    (∀ j : Nat, j < ws.length → validRow m (simulate xs (s+j)) (ws[j]?.getD default) = true) ∧
    endTest m root (simulate xs (s+ws.length)) = true := by
  induction ws generalizing s with
  | nil => exact ⟨by simp,ok⟩
  | cons a as ih =>
    rw [sweep] at ok
    split at ok
    · next e =>
      obtain ⟨rows,last⟩ := ih (s+1) ok
      constructor
      · intro j hj
        cases j with
        | zero => exact e
        | succ j =>
          rw [show s+j.succ = s+1+j by omega]
          exact rows j (by simp at hj; exact hj)
      · rw [List.length_cons,show s+(as.length+1)=s+1+as.length by omega]
        exact last
    · contradiction

structure TailFacts (w : Spec M) (root : List P) : Prop where
  good : (Scheme.ok w.model) = true
  pos : 0 < w.period
  row : ∀ r : Nat, r < w.period →
    Scheme.total w.model (simulate root r) = w.coef r ∧ 0 < (w.coef r).second ∧
    live (simulate root r) = decode w.model (simulate root r) 0
  last : live (simulate root w.period) = decode w.model (simulate root 0) 1

theorem tailFacts {w : Spec M} {root : List P} (ok : verifyTail w root = true) : TailFacts w root := by
  simp only [verifyTail,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨rows,last⟩ := sweep_spec (xs := root) 0 w.weights ok.2
  rw [Nat.zero_add,endTest,Bool.and_eq_true,beq_iff_eq] at last
  refine ⟨ok.1.1,ok.1.2,?_,subset_sound ok.1.1 (simND _ _) last.1 last.2⟩
  intro r hr
  have h := rows r hr
  simp only [Nat.zero_add,validRow,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at h
  refine ⟨h.1.1.2,h.1.1.1,subset_sound ok.1.1 (simND _ _) ?_ h.2⟩
  rw [h.1.1.2]
  simpa [Poly.eval,choose2] using h.1.2

theorem first_cycle {w : Spec M} {root : List P} (a : TailFacts w root)
    (s : Nat) (hs : s ≤ w.period) :
    run (live root) s = picture w.model w.period (run (live root)) s := by
  have hp := a.pos
  rcases Nat.eq_or_lt_of_le hs with rfl|h
  · change run (live root) w.period = _
    have e := a.last
    unfold picture
    simp only [Nat.div_self hp,Nat.mod_self]
    rw [← simCorrect root w.period,← simCorrect root 0]
    exact e
  · unfold picture
    simp only [Nat.div_eq_of_lt h,Nat.mod_eq_of_lt h]
    rw [← simCorrect]
    exact (a.row s h).2.2

theorem run_picture {w : Spec M} {root : List P} (a : TailFacts w root) (s : Nat) :
    run (live root) s = picture w.model w.period (run (live root)) s := by
  have early (r : Nat) (hr : r < w.period) :
      step (picture w.model w.period (run (live root)) r) =
        picture w.model w.period (run (live root)) (r+1) := by
    have l := first_cycle a r (Nat.le_of_lt hr)
    have h := first_cycle a (r+1) hr
    calc
      _ = step (run (live root) r) := congrArg step l.symm
      _ = _ := h
  induction s with
  | zero => exact first_cycle a 0 (by omega)
  | succ s ih =>
    change step (run (live root) s) = _
    exact (congrArg step ih).trans (propagate (f := run (live root)) a.good a.pos early s)

-- The finite phase boards are run b (start+r), 0 ≤ r < period. The query
-- translates only the probed cell, independently of the number of cycles.
def query (b : Board) (w : Spec M) (t : Nat) : Board :=
  if t < w.start then run b t else
    picture w.model w.period (run (run b w.start)) (t-w.start)

omit [Scheme M] in
def count (seed : List P) (w : Spec M) (t : Nat) :=
  if t < w.start then (simulate seed t).length else
    let s := t-w.start
    (w.coef (s%w.period)).eval (s/w.period)

theorem allBoards {b : Board} {w : Spec M} (ok : Checked b w) (t : Nat) :
    run b t = query b w t := by
  obtain ⟨root,h,v⟩ := ok
  unfold query
  split
  · rfl
  · have eq := run_picture (tailFacts v) (t-w.start)
    rw [h,← eq,← h,← run_add,show w.start+(t-w.start) = t by omega]

theorem population_after {b : Board} {w : Spec M} (ok : Checked b w) (s : Nat) :
    Population (run b (w.start+s)) ((w.coef (s%w.period)).eval (s/w.period)) := by
  obtain ⟨root,h,v⟩ := ok
  have a := tailFacts v
  have hp := a.pos
  have e := counts a.good (simND root (s%w.period)) (s/w.period)
  rw [(a.row _ (Nat.mod_lt _ hp)).1] at e
  rw [run_add,h,run_picture a s]
  unfold picture
  rw [← simCorrect root (s%w.period)]
  exact e

theorem allPopulations {seed : List P} {w : Spec M} (ok : Checked (live seed) w) (t : Nat) :
    Population (run (live seed) t) (count seed w t) := by
  unfold count
  split
  · rw [← simCorrect]
    exact ⟨_,simND _ _,rfl,live_spec _⟩
  · have h := population_after ok (t-w.start)
    rw [show w.start+(t-w.start)=t by omega] at h
    exact h

theorem allQuadratic {b : Board} {w : Spec M} (ok : Checked b w)
    (r : Nat) (hr : r < w.period) :
    0 < (w.coef r).second ∧ ∀ n : Nat,
      Population (run b (w.start+(r+n*w.period))) ((w.coef r).eval n) ∧
      (w.coef r).eval (n+2) + (w.coef r).eval n =
        2*(w.coef r).eval (n+1) + (w.coef r).second := by
  have good : 0 < (w.coef r).second := by
    obtain ⟨_,_,v⟩ := ok
    exact ((tailFacts v).row r hr).2.1
  refine ⟨good,fun n => ⟨?_,quadratic _ _⟩⟩
  have h := population_after ok (r+n*w.period)
  simp only [Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt hr,
    Nat.add_mul_div_right _ _ (by omega : 0 < w.period),Nat.div_eq_of_lt hr,Nat.zero_add] at h
  exact h

#print axioms Region.Family.checked
#print axioms Region.Family.allBoards
#print axioms Region.Family.allPopulations
#print axioms Region.Family.allQuadratic
end Region.Family
