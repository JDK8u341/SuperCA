-- The strict extension result quantifies over every prefix, phase table
-- and sequence of ordinary projection cuts, including empty layers.
import Hidden
import Gapless
set_option autoImplicit false
set_option maxHeartbeats 1800000
namespace Inside
open Space Region Region.Layer

theorem aliveEarlier {b : Board} {s t : Nat} (le : s ≤ t)
    (later : NonemptyBoard (run b t)) : NonemptyBoard (run b s) := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le le
  rw [run_add] at later
  apply Classical.byContradiction
  intro absent
  have dead : run b s = fun _ _ => false := by
    funext x y
    cases e : run b s x y with
    | false => rfl
    | true => exact False.elim (absent ⟨⟨x,y⟩,e⟩)
  have still : run (fun _ _ => false) k = fun _ _ => false := by
    clear le later
    induction k with
    | zero => rfl
    | succ k ih => rw [run,ih]; rfl
  rw [dead,still] at later
  obtain ⟨_,e⟩ := later
  contradiction

theorem stays {a : List P} {p : Nat} {v : P} (hp : 0 < p)
    (wrap : run (live a) p = shift v (live a)) (ne : a ≠ []) (t : Nat) :
    NonemptyBoard (run (live a) t) := by
  apply aliveEarlier (t := 0+t*p) (by rw [Nat.zero_add]; exact Nat.le_mul_of_pos_right t hp)
  rw [period_run wrap]
  obtain ⟨z,hz⟩ := List.exists_mem_of_ne_nil _ ne
  refine ⟨add z (scale t v),?_⟩
  simp only [onCell,shift,add,Int.add_sub_cancel,run]
  exact (live_spec _ _).mpr hz

theorem grows {body : Spec} {b : List P} {cuts : List Cut} (u : Result body b cuts)
    (t : Nat) : NonemptyBoard (run (live b) t) := by
  apply aliveEarlier (t := 0+(t+2)*body.period) (by
    have := Nat.le_mul_of_pos_right (t+2) u.hp
    omega)
  have h := u.growth 0 u.hp
  have c : 0 < choose2 (t+2) := by rw [choose_succ]; omega
  have pos := Nat.mul_pos h c
  obtain ⟨ps,_,len,eq⟩ := u.count 0 u.hp (t+2)
  have ne : ps ≠ [] := by
    intro e
    rw [e,List.length_nil,Poly.eval] at len
    omega
  obtain ⟨z,hz⟩ := List.exists_mem_of_ne_nil _ ne
  exact ⟨z,(eq z).mpr hz⟩

def ByLines (cuts : List Cut) := ∀ c ∈ cuts, c.path = none

theorem noLines (S : Nat) {ys : List P} (reach : run (live seed) S = live ys)
    {body : Spec} (zero : body.start = 0) {cuts : List Cut} (old : ByLines cuts)
    (ok : Layer.test body ys cuts = true) : False := by
  induction cuts generalizing ys with
  | nil =>
    change Region.verify ys body = true at ok
    have v := Region.verified ok
    apply noChart
    refine ⟨body.c,body.period,S,dictionary (ph ys body),v.chart,v.positive,fun t => ?_⟩
    rw [run_add,reach]
    have e := all_future v t
    rw [zero,Nat.zero_add] at e
    exact e
  | cons c tail ih =>
    rw [Layer.test,Bool.and_eq_true] at ok
    let a := top c ys
    let b := rest c ys
    by_cases empty : a = []
    · have subeq : live ys = live b := by
        rw [cut_eq c ys]
        change union (live a) _ = _
        rw [empty]
        funext x y
        have off : live [] x y = false := by
          have e := live_spec [] ⟨x,y⟩
          simp only [List.not_mem_nil,iff_false,Bool.not_eq_true] at e
          exact e
        rw [union,off,Bool.false_or]
      exact ih (reach.trans subeq) (fun k hk => old k (List.mem_cons_of_mem _ hk)) ok.2
    have u := solution zero ok.2
    have yes := ok.1
    simp only [compatible,old c (List.mem_cons_self ..),Bool.and_eq_true] at yes
    have pair := joint_sound (a := a) (b := b) 0 body.period yes.2
    simp only [Nat.zero_add,live_map] at pair
    have wrap : run (live a) body.period = shift c.delta (live a) := pair.2
    have sep := forever u.hp wrap (u.bound _ _ yes.1) pair.1
    let t := 56+3*S
    have eq : state S = union (run (live a) t) (run (live b) t) := by
      rw [state,show 56+4*S=S+t by unfold t; omega,run_add,reach,cut_eq c ys,union_run sep]
    exact unsplit S eq (sep t) (stays u.hp wrap empty t) (grows u t)

theorem excludesLines (z : Layer.Pack) (h : ByLines z.cuts) :
    Layer.verify seed z ≠ true :=
  fun e => noLines z.w.start (simCorrect seed _).symm (body := z.body) rfl h e

theorem strict : (¬ HasChart (live seed)) ∧
    (∀ z : Layer.Pack, ByLines z.cuts → Layer.verify seed z ≠ true) ∧
    SuperCA.Sound seed (.layers model) := ⟨noChart,excludesLines,sound⟩

#print axioms Inside.strict
end Inside
