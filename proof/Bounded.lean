import LayerInput
import Unified
set_option autoImplicit false
set_option maxHeartbeats 1800000
namespace SuperCA.FiniteMotion
open Region Region.Layer Space

-- A finite stationary periodic residue plus independent translating groups.
-- The projection checks are the same ones used for a growing core.
def limit (cs : List Cut) (h : P) (s : Int) :=
  decide (0 ≤ s) && cs.all (fun c => decide (proj h c.delta ≤ s))

def test (period : Nat) (xs : List P) : List Cut → Bool
  | [] => connects xs xs period
  | c::cs =>
    let a := top c xs
    let b := rest c xs
    limit cs c.normal (proj c.normal c.delta) &&
      joint c.normal (a.map (fun p => add p c.delta)) (distinct a) (distinct b) period &&
      test period b cs

def pose (r n : Nat) (xs : List P) : List Cut → Board
  | [] => live (simulate xs r)
  | c::cs =>
    union (shift (scale n c.delta) (live (simulate (top c xs) r))) (pose r n (rest c xs) cs)

def size (r : Nat) (xs : List P) : List Cut → Nat
  | [] => (simulate xs r).length
  | c::cs => (simulate (top c xs) r).length + size r (rest c xs) cs

structure Facts (period : Nat) (xs : List P) (cs : List Cut) : Prop where
  bound : ∀ h : P, ∀ s : Int, limit cs h s = true → Dominated period (live xs) h s
  board : ∀ r : Nat, r < period → ∀ n : Nat, run (live xs) (r+n*period) = pose r n xs cs
  count : ∀ r : Nat, r < period → ∀ n : Nat,
    Population (run (live xs) (r+n*period)) (size r xs cs)

theorem solution {p : Nat} (hp : 0 < p) {xs : List P} {cs : List Cut}
    (ok : test p xs cs = true) : Facts p xs cs := by
  induction cs generalizing xs with
  | nil =>
    have wrap : run (live xs) p = shift ⟨0,0⟩ (live xs) := by
      rw [connected (show connects xs xs p = true from ok)]
      funext x y
      simp [shift]
    have period (r n : Nat) : run (live xs) (r+n*p) = live (simulate xs r) := by
      rw [period_run wrap,simCorrect]
      funext x y
      simp [shift,scale]
    constructor
    · intro h s u
      simp only [limit,Bool.and_eq_true,decide_eq_true_eq] at u
      apply motion_bound wrap
      simpa [proj] using u.1
    · exact fun r _ n => period r n
    · intro r _ n
      rw [period]
      exact ⟨_,simND _ _,rfl,live_spec _⟩
  | cons c cs ih =>
    simp only [test,Bool.and_eq_true] at ok
    let a := top c xs
    let b := rest c xs
    have u := ih ok.2
    have pair := joint_sound (a := a) (b := b) 0 p ok.1.2
    simp only [Nat.zero_add,live_map] at pair
    have wrap : run (live a) p = shift c.delta (live a) := pair.2
    have sep := forever hp wrap (u.bound _ _ ok.1.1) pair.1
    constructor
    · intro h s e
      simp only [limit,Bool.and_eq_true,List.all_cons,decide_eq_true_eq] at e
      have low : limit cs h s = true := by
        simp only [limit,Bool.and_eq_true,decide_eq_true_eq]
        exact ⟨e.1,e.2.2⟩
      rw [cut_eq c xs]
      exact union_bound sep (motion_bound wrap _ _ e.2.1) (u.bound _ _ low)
    · intro r hr n
      calc
        _ = run (union (live a) (live b)) (r+n*p) := by rw [← cut_eq]
        _ = _ := by rw [union_run sep,period_run wrap,u.board r hr n,pose,simCorrect]
    · intro r hr n
      have orig : Population (run (live a) r) (simulate a r).length := by
        rw [← simCorrect]
        exact ⟨_,simND _ _,rfl,live_spec _⟩
      have mov : Population (run (live a) (r+n*p)) (simulate a r).length := by
        rw [period_run wrap]
        exact shift_count orig _
      have h := union_count (sep (r+n*p)) mov (u.count r hr n)
      rw [← union_run sep,← cut_eq] at h
      exact h

theorem everyFrame {p : Nat} (hp : 0 < p) {xs : List P} {cs : List Cut}
    (ok : test p xs cs = true) (t : Nat) :
    run (live xs) t = pose (t%p) (t/p) xs cs ∧
    Population (run (live xs) t) (size (t%p) xs cs) := by
  have u := solution hp ok
  have e := u.board (t%p) (Nat.mod_lt _ hp) (t/p)
  have pop := u.count (t%p) (Nat.mod_lt _ hp) (t/p)
  have eq : t%p+(t/p)*p=t := by rw [Nat.mul_comm,Nat.add_comm,Nat.div_add_mod]
  rw [eq] at e pop
  exact ⟨e,pop⟩

-- A positive second difference in every phase contradicts a constant tail.
theorem noQuadratic {xs : List P} {T N : Nat}
    (flat : ∀ t : Nat, T ≤ t → Population (run (live xs) t) N) (w : Program) :
    check xs w ≠ true := by
  intro h
  have v := check_sound h
  obtain ⟨positive,quadratic⟩ := v.growth 0 v.pos
  have fixed (n : Nat) (hn : T ≤ n) : (weights xs 0 w).eval n = N := by
    have mul : n ≤ n*period w := Nat.le_mul_of_pos_right n v.pos
    exact population_unique (quadratic n).1 (flat _ (by omega))
  have e := (quadratic T).2
  rw [fixed _ (by omega),fixed T (by omega),fixed _ (by omega)] at e
  omega

#print axioms SuperCA.FiniteMotion.everyFrame
#print axioms SuperCA.FiniteMotion.noQuadratic
end SuperCA.FiniteMotion
