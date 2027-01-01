import Sparse
import Counts
set_option autoImplicit false
set_option maxHeartbeats 1400000

namespace Region
open Space Std

-- SCR2 stores no phase tables. Both implementations rebuild them from
-- the input. The list of polynomials has exactly one entry per phase.
structure Spec where
  c : Chart
  start : Nat
  weights : List Poly
  deriving Inhabited, Repr

def Spec.period (w : Spec) := w.weights.length
def Spec.coef (w : Spec) (r : Nat) := w.weights[r]?.getD default

def learn (c : Chart) (xs : List P) : List Key :=
  distinct (xs.map (key c 0))

theorem learnCorrect {c : Chart} (hc : valid c = true) (xs : List P) :
    Correct c (learn c xs) := by
  refine ⟨distinctND _,?_⟩
  intro k hk
  obtain ⟨p,_,rfl⟩ := List.mem_map.mp ((mem_distinct _ k).mp hk)
  exact key_good hc 0 p

def ph (seed : List P) (w : Spec) (r : Nat) :=
  learn w.c (simulate seed (w.start+r))
def tailFrame (seed : List P) (w : Spec) (s : Nat) : Board :=
  frame w.c w.period (dictionary (ph seed w)) s

def testRow (c : Chart) (xs : List P) (a : Poly) : Bool :=
  (total c (learn c xs) == a) && (a.base == xs.length) && (0 < a.second)

def endpoint (c : Chart) (ks : List Key) (xs : List P) : Bool :=
  let m := HashMap.unitOfList ks
  ((total c ks).eval 1 == xs.length) &&
    xs.all (fun p => m.contains (key c 1 (sub p c.drift)))

-- Linear sweep over the observed prefix and one cycle. Each transition
-- is computed once. At the endpoint both size and inclusion are checked.
def loop (c : Chart) (ks : List Key) (xs : List P) : List Poly → Bool
  | [] => endpoint c ks xs
  | a::as => testRow c xs a && loop c ks (sparseStep xs) as

def verify (seed : List P) (w : Spec) : Bool :=
  let xs := simulate seed w.start
  valid w.c && (0 < w.period) && loop w.c (learn w.c xs) xs w.weights

theorem loop_spec {c : Chart} {ks : List Key} {seed : List P} (s : Nat) (ws : List Poly)
    (ok : loop c ks (simulate seed s) ws = true) :
    (∀ j : Nat, j < ws.length → testRow c (simulate seed (s+j)) (ws[j]?.getD default) = true) ∧
    endpoint c ks (simulate seed (s+ws.length)) = true := by
  induction ws generalizing s with
  | nil => exact ⟨by simp,ok⟩
  | cons a as ih =>
    rw [loop,Bool.and_eq_true] at ok
    obtain ⟨h,last⟩ := ih (s+1) ok.2
    constructor
    · intro j hj
      cases j with
      | zero => exact ok.1
      | succ j =>
        rw [show s+j.succ = s+1+j by omega]
        exact h j (by simp at hj; exact hj)
    · rw [List.length_cons,show s+(as.length+1) = s+1+as.length by omega]
      exact last

structure Verified (seed : List P) (w : Spec) : Prop where
  chart : valid w.c = true
  positive : 0 < w.period
  rows : ∀ r : Nat, r < w.period →
    total w.c (ph seed w r) = w.coef r ∧
    (w.coef r).base = (simulate seed (w.start+r)).length ∧
    0 < (w.coef r).second
  wrap : endpoint w.c (ph seed w 0) (simulate seed (w.start+w.period)) = true

theorem verified {seed : List P} {w : Spec} (ok : verify seed w = true) : Verified seed w := by
  simp only [verify,Bool.and_eq_true,decide_eq_true_eq] at ok
  have ⟨rows,wrap⟩ := loop_spec (seed := seed) w.start w.weights ok.2
  refine ⟨ok.1.1,ok.1.2,?_,wrap⟩
  intro r hr
  have h := rows r hr
  simp only [testRow,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at h
  exact ⟨h.1.1,h.1.2,h.2⟩

theorem phase_equals {seed : List P} {w : Spec} (v : Verified seed w) (s : Nat)
    (subkeys : ∀ p ∈ simulate seed (w.start+s),
      worldKey w.c s w.period p ∈ ph seed w (s%w.period))
    (len : (total w.c (ph seed w (s%w.period))).eval (s/w.period) =
        (simulate seed (w.start+s)).length) :
    run (live seed) (w.start+s) = tailFrame seed w s := by
  let ks := ph seed w (s%w.period)
  have hk : Correct w.c ks := learnCorrect v.chart _
  have incl : simulate seed (w.start+s) ⊆ located w.c (s/w.period) ks :=
    fun {p} hp => (located_spec v.chart hk _ p).mpr (subkeys p hp)
  have len' : (located w.c (s/w.period) ks).length ≤
      (simulate seed (w.start+s)).length := by
    rw [locatedLen]
    exact Nat.le_of_eq len
  rw [← simCorrect]
  funext x y
  let p : P := ⟨x,y⟩
  rw [Bool.eq_iff_iff,live_spec _ p,sameSet (simND _ _) incl len' p,located_spec v.chart hk]
  change worldKey w.c s w.period p ∈ ks ↔
    (ks.any fun z => decide (worldKey w.c s w.period p = z)) = true
  rw [List.any_eq_true]
  constructor
  · exact fun h => ⟨_,h,decide_eq_true rfl⟩
  · rintro ⟨z,hz,e⟩
    exact of_decide_eq_true e ▸ hz

theorem first_cycle {seed : List P} {w : Spec} (v : Verified seed w)
    (s : Nat) (hs : s ≤ w.period) : run (live seed) (w.start+s) = tailFrame seed w s := by
  have hp := v.positive
  rcases Nat.eq_or_lt_of_le hs with rfl | h
  · have last := v.wrap
    simp only [endpoint,Bool.and_eq_true,beq_iff_eq,List.all_eq_true,
      HashMap.contains_iff_mem,HashMap.mem_unitOfList,List.contains_iff_mem] at last
    apply phase_equals v
    · intro p hmem
      simp only [Nat.mod_self,worldKey,relative,Nat.div_self hp,Int.natCast_one,scale,Int.one_mul]
      exact last.2 p hmem
    · rw [Nat.mod_self,Nat.div_self hp]
      exact last.1
  · have ⟨eq,len,_⟩ := v.rows s h
    apply phase_equals v
    · intro p hmem
      simp only [Nat.mod_eq_of_lt h,worldKey,relative,Nat.div_eq_of_lt h,Int.natCast_zero,
        scale,Int.zero_mul,sub,Int.sub_zero,ph,learn,mem_distinct]
      exact List.mem_map.mpr ⟨p,hmem,rfl⟩
    · rw [Nat.mod_eq_of_lt h,Nat.div_eq_of_lt h,eq]
      simpa [Poly.eval,choose2] using len

theorem all_future {seed : List P} {w : Spec} (v : Verified seed w) (s : Nat) :
    run (live seed) (w.start+s) = tailFrame seed w s := by
  have early (r : Nat) (hr : r < w.period) :
      step (tailFrame seed w r) = tailFrame seed w (r+1) := by
    rw [← first_cycle v r (by omega),← first_cycle v (r+1) (by omega)]
    rfl
  induction s with
  | zero => exact first_cycle v 0 (by omega)
  | succ s ih =>
    rw [Nat.add_succ,run,ih]
    exact advance v.chart v.positive early s

def query (seed : List P) (w : Spec) (t : Nat) : Board :=
  if t < w.start then live (simulate seed t) else tailFrame seed w (t-w.start)
def count (seed : List P) (w : Spec) (t : Nat) : Nat :=
  if t < w.start then (simulate seed t).length else
    let d := t - w.start
    (w.coef (d%w.period)).eval (d/w.period)

theorem verify_board {seed : List P} {w : Spec} (ok : verify seed w = true) (t : Nat) :
    run (live seed) t = query seed w t := by
  unfold query
  split
  · exact (simCorrect _ _).symm
  · have h := all_future (verified ok) (t-w.start)
    rw [show w.start+(t-w.start) = t by omega] at h
    exact h

theorem verify_population {seed : List P} {w : Spec} (ok : verify seed w = true) (t : Nat) :
    Population (run (live seed) t) (count seed w t) := by
  have v := verified ok
  rw [verify_board ok]
  unfold count query
  split
  · exact ⟨_,simND _ _,rfl,live_spec _⟩
  · dsimp only
    have h := exactCount v.chart w.period (ph seed w) (t-w.start) (learnCorrect v.chart _)
    rw [(v.rows _ (Nat.mod_lt _ v.positive)).1] at h
    exact h

theorem verify_quadratic {seed : List P} {w : Spec} (ok : verify seed w = true) (r : Nat)
    (hr : r < w.period) : 0 < (w.coef r).second ∧ ∀ n : Nat,
      Population (run (live seed) (w.start + (r+n*w.period))) ((w.coef r).eval n) ∧
      (w.coef r).eval (n+2) + (w.coef r).eval n =
        2*(w.coef r).eval (n+1) + (w.coef r).second := by
  have v := verified ok
  refine ⟨(v.rows r hr).2.2,fun n => ⟨?_,quadratic _ _⟩⟩
  have h := verify_population ok (w.start + (r+n*w.period))
  simp only [count,ite_eq_right (by omega : ¬w.start+(r+n*w.period) < w.start),
    Nat.add_sub_cancel_left,Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt hr,
    Nat.add_mul_div_right _ _ v.positive,Nat.div_eq_of_lt hr,Nat.zero_add] at h
  exact h

#print axioms Region.verify_board
#print axioms Region.verify_population
#print axioms Region.verify_quadratic
end Region
