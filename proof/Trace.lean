import Selection
set_option autoImplicit false
set_option maxHeartbeats 2100000
namespace Region.Layer
open Space

-- Two translated points can agree only at a common nonnegative integer
-- time. Derive a candidate from any nonconstant coordinate and check both.
def meet (q v p d : P) : Bool :=
  let a := sub v d
  let b := sub p q
  let i := if a.x ≠ 0 then b.x/a.x else if a.y ≠ 0 then b.y/a.y else 0
  decide (0 ≤ i ∧ scale i a = b)

theorem met {q v p d : P} {n : Nat} (h : sub (add q (scale n v)) (scale n d) = p) :
    meet q v p d = true := by
  have e : sub p q = scale n (sub v d) := by
    rw [← h]
    ext <;> simp only [sub,add,scale] <;> grind
  unfold meet
  rw [e]
  generalize sub v d = a
  by_cases hx : a.x ≠ 0
  · simp only [scale,ite_eq_left hx,Int.mul_ediv_cancel _ hx,decide_eq_true_eq]
    exact ⟨Int.natCast_nonneg _,True.intro⟩
  · by_cases hy : a.y ≠ 0
    · simp only [scale,ite_eq_right hx,ite_eq_left hy,Int.mul_ediv_cancel _ hy,decide_eq_true_eq]
      exact ⟨Int.natCast_nonneg _,True.intro⟩
    · simp [scale,show a.x = 0 by omega,show a.y = 0 by omega]

def trace (s : Path) (v : P) (w : Spec) (r : Nat) (xs : List P) : List Cut → P → Bool
  | [] =>
    let ks := ph xs w r
    fun q => clearPath s w.c v q ks
  | c::cs =>
    let further := trace s v w r (rest c xs) cs
    let batch := simulate (top c xs) r
    fun q => (batch.all (fun p => !meet q v p c.delta)) && further q

theorem trace_sound {w : Spec} (hc : valid w.c = true) (zero : w.start = 0)
    {s : Path} {v q : P} (hs : s.ok w.c v = true)
    {r : Nat} (hr : r < w.period) {xs : List P} {cs : List Cut}
    (e : trace s v w r xs cs q = true) (n : Nat) :
    atPhase w r n xs cs (add q (scale n v)).x (add q (scale n v)).y = false := by
  induction cs generalizing xs with
  | nil =>
    have never := pathFree hc hs (ks := ph xs w r) (q := q) e n
    have locEq : sub (add q (scale n v)) (scale n w.c.drift) = loc w.c v q n := by
      ext <;> simp only [loc,sub,add,scale] <;> grind
    rw [atPhase,query,zero,ite_eq_right (by omega),Nat.sub_zero]
    change frame _ _ _ _ (add q (scale n v)).x (add q (scale n v)).y = false
    simp only [frame,worldKey,relative,Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt hr,
      Nat.add_mul_div_right _ _ (by omega : 0 < w.period),Nat.div_eq_of_lt hr,Nat.zero_add,
      show (⟨(add q (scale n v)).x,(add q (scale n v)).y⟩ : P) = add q (scale n v) from rfl,
      locEq,dictionary]
    simp
    intro a ha same
    exact never (same.symm ▸ ha)
  | cons c cs ih =>
    rw [trace,Bool.and_eq_true] at e
    rw [atPhase,union,ih e.2,Bool.or_false]
    let z := sub (add q (scale n v)) (scale n c.delta)
    change live (simulate (top c xs) r) z.x z.y = false
    cases h : live (simulate (top c xs) r) z.x z.y with
    | false => rfl
    | true =>
      have no := List.all_eq_true.mp e.1 z ((live_spec _ z).mp h)
      simp [met (q := q) (v := v) (n := n) (d := c.delta) (show sub _ _ = z from rfl)] at no

def near (p : P) : List P :=
  (List.range 5).flatMap fun (i : Nat) => (List.range 5).map fun (j : Nat) =>
    ⟨p.x+i-2,p.y+j-2⟩

theorem mem_near {p q : P} (x : p.x-2 ≤ q.x ∧ q.x ≤ p.x+2)
    (y : p.y-2 ≤ q.y ∧ q.y ≤ p.y+2) : q ∈ near p := by
  exact List.mem_flatMap.mpr ⟨(q.x-p.x+2).toNat,List.mem_range.mpr (by omega),
    List.mem_map.mpr ⟨(q.y-p.y+2).toNat,List.mem_range.mpr (by omega),
      by ext <;> dsimp only <;> omega⟩⟩

def safe (s : Path) (v : P) (w : Spec) (a b : List P) (cs : List Cut) : Bool :=
  s.ok w.c v && connects a (a.map (fun p => add p v)) w.period &&
    (List.range w.period).all fun r =>
      let test := trace s v w r b cs
      (simulate a r).all fun p => (near p).all test

theorem safe_sound {w : Spec} (hc : valid w.c = true) (zero : w.start = 0)
    {s : Path} {v : P} {a b : List P} {cs : List Cut}
    (hp : 0 < w.period)
    (other : ∀ r : Nat, r < w.period → ∀ n : Nat,
      run (live b) (r+n*w.period) = atPhase w r n b cs)
    (ok : safe s v w a b cs = true) :
    run (live a) w.period = shift v (live a) ∧
      ∀ t : Nat, Apart (run (live a) t) (run (live b) t) := by
  simp only [safe,Bool.and_eq_true,List.all_eq_true,List.mem_range] at ok
  have wrap := connected ok.1.2
  rw [live_map] at wrap
  refine ⟨wrap,fun t => ?_⟩
  let r := t%w.period
  let n := t/w.period
  have hr : r < w.period := Nat.mod_lt _ hp
  have et : t = r+n*w.period := by
    unfold n r
    rw [Nat.mul_comm,Nat.add_comm,Nat.div_add_mod]
  rw [et,period_run wrap,other r hr n,← simCorrect a r]
  intro z
  by_cases e : EmptyAt (shift (scale n v) (live (simulate a r))) z
  · exact .inl e
  right
  intro i j hi hj
  cases g : atPhase w r n b cs (z.x+i) (z.y+j) with
  | false => rfl
  | true =>
    exfalso
    apply e
    intro u k hu hk
    let p := sub ⟨z.x+u,z.y+k⟩ (scale n v)
    let q := sub ⟨z.x+i,z.y+j⟩ (scale n v)
    change live (simulate a r) p.x p.y = false
    cases h : live (simulate a r) p.x p.y with
    | false => rfl
    | true =>
      have hit := ok.2 r hr p ((live_spec _ p).mp h) q (mem_near
        (by simp only [p,q,sub]; omega) (by simp only [p,q,sub]; omega))
      have dead := trace_sound hc zero ok.1.1 hr hit n
      rw [show add q (scale n v) = ⟨z.x+i,z.y+j⟩ by ext <;> simp [q,sub,add]] at dead
      exact absurd g (by rw [show atPhase w r n b cs (z.x+i) (z.y+j) = false from dead]; decide)

#print axioms Region.Layer.safe_sound
end Region.Layer
