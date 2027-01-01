import Contact
set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace Region.Layer
open Space

def compatible (w : Spec) (c : Cut) (a b : List P) (cs : List Cut) : Bool :=
  match c.path with
  | none =>
    bounded w cs c.normal (proj c.normal c.delta) &&
      joint c.normal (a.map (fun p => add p c.delta)) (distinct a) (distinct b) w.period
  | some s => if s.contact then contact s c.delta w a b cs else safe s c.delta w a b cs

def test (w : Spec) (xs : List P) : List Cut → Bool
  | [] => verify xs w
  | c::cs =>
    compatible w c (top c xs) (rest c xs) cs && test w (rest c xs) cs

theorem test_valid {w : Spec} {xs : List P} {cs : List Cut} (ok : test w xs cs = true) :
    valid w.c = true := by
  induction cs generalizing xs with
  | nil => exact (verified (seed := xs) (w := w) ok).chart
  | cons c cs ih =>
    rw [test,Bool.and_eq_true] at ok
    exact ih ok.2

def addBase (a : Nat) (q : Poly) : Poly := { q with base := a+q.base }

def coef (w : Spec) (r : Nat) (xs : List P) : List Cut → Poly
  | [] => w.coef r
  | c::cs => addBase (simulate (top c xs) r).length (coef w r (rest c xs) cs)

structure Result (w : Spec) (xs : List P) (cs : List Cut) : Prop where
  hp : 0 < w.period
  bound : ∀ h : P, ∀ s : Int, bounded w cs h s = true → Dominated w.period (live xs) h s
  growth : ∀ r : Nat, r < w.period → 0 < (coef w r xs cs).second
  board : ∀ r : Nat, r < w.period → ∀ n : Nat,
    run (live xs) (r+n*w.period) = atPhase w r n xs cs
  count : ∀ r : Nat, r < w.period → ∀ n : Nat,
    Population (run (live xs) (r+n*w.period)) ((coef w r xs cs).eval n)

theorem compatible_sound {w : Spec} (zero : w.start = 0) (hc : valid w.c = true)
    {c : Cut} {a b : List P} {cs : List Cut}
    (u : Result w b cs) (ok : compatible w c a b cs = true) :
    run (live a) w.period = shift c.delta (live a) ∧
      ∀ t : Nat, Works (run (live a) t) (run (live b) t) := by
  cases e : c.path with
  | some s =>
    simp only [compatible,e] at ok
    split at ok
    · exact contact_sound hc zero u.hp u.board ok
    · obtain ⟨e,yes⟩ := safe_sound hc zero u.hp u.board ok
      exact ⟨e,fun t => Apart.works (yes t)⟩
  | none =>
    simp only [compatible,e,Bool.and_eq_true] at ok
    have pair := joint_sound (a := a) (b := b) 0 w.period ok.2
    simp only [Nat.zero_add,live_map] at pair
    have sep := forever u.hp pair.2 (u.bound _ _ ok.1) pair.1
    exact ⟨pair.2,fun t => Apart.works (patch_side (sep t))⟩

theorem solution {w : Spec} (start : w.start = 0) {xs : List P} {cs : List Cut}
    (ok : test w xs cs = true) : Result w xs cs := by
  induction cs generalizing xs with
  | nil =>
    rw [test] at ok
    refine ⟨(verified ok).positive,?_,?_,?_,?_⟩
    · intro h s e
      rw [bounded,Bool.and_eq_true] at e
      exact body_bound ok start h s e.1
    · intro r hr; exact (verify_quadratic ok r hr).1
    · intro r _ n; exact verify_board ok _
    · intro r hr n
      have h := ((verify_quadratic ok r hr).2 n).1
      rw [start,Nat.zero_add] at h
      exact h
  | cons c cs ih =>
    simp only [test,Bool.and_eq_true] at ok
    have u := ih ok.2
    let a := top c xs
    let b := rest c xs
    obtain ⟨wrap,sep⟩ := compatible_sound start (test_valid ok.2) u ok.1
    refine ⟨u.hp,?_,?_,?_,?_⟩
    · intro h s e
      have hi : proj h c.delta ≤ s := by
        simp only [bounded,Bool.and_eq_true,List.all_cons,decide_eq_true_eq] at e
        exact e.2.1
      have lo : bounded w cs h s = true := by
        simp only [bounded,Bool.and_eq_true,List.all_cons] at e ⊢
        exact ⟨e.1,e.2.2⟩
      rw [cut_eq c xs]
      exact Works.bound sep (motion_bound wrap _ _ hi) (u.bound _ _ lo)
    · intro r hr; exact u.growth r hr
    · intro r hr n
      calc
        _ = run (union (live a) (live b)) (r+n*w.period) := by rw [← cut_eq]
        _ = _ := by
          rw [Works.runEq sep,period_run wrap,u.board r hr n,atPhase,simCorrect]
    · intro r hr n
      have orig : Population (run (live a) r) (simulate a r).length := by
        rw [← simCorrect]
        exact ⟨_,simND _ _,rfl,live_spec _⟩
      have mov : Population (run (live a) (r+n*w.period)) (simulate a r).length := by
        rw [period_run wrap]
        exact shift_count orig _
      have h := Works.count (sep (r+n*w.period)) mov (u.count r hr n)
      have eq : (coef w r xs (c::cs)).eval n =
          (simulate a r).length + (coef w r b cs).eval n := by
        simp only [coef,Poly.eval,addBase,a,b]
        omega
      rw [eq]
      have joined := Works.runEq sep (r+n*w.period)
      rw [← joined,← cut_eq] at h
      exact h

#print axioms Region.Layer.solution
end Region.Layer
