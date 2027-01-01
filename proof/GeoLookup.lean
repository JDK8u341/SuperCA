-- Locate by jumping whole rounds. The recurrence parameter grows at
-- least twice as fast at each return, and no stack is expanded here.
import GeoClock
set_option autoImplicit false
set_option maxHeartbeats 2400000
namespace SuperCA.Geometric
open Space Region Region.Layer Region.Output

def pick (gain bound q : Nat) : Nat :=
  if advance gain q ≤ bound then pick gain bound (advance gain q) else q
termination_by bound-q
decreasing_by unfold advance at *; omega

namespace Model

def current (m : Model) (t : Nat) := pick m.gain ((t-m.start)/m.stride) 0

structure Contains (m : Model) (xs : Pic) (t q : Nat) : Prop where
  past : m.instant q ≤ t
  future : t < m.instant (advance m.gain q)
  reached : run (live xs) (m.instant q) = m.origin q

namespace Valid
variable {m : Model} {xs : Pic}

theorem index_le (v : m.Valid xs) {t : Nat} (ht : m.start ≤ t) (j : Nat) :
    j ≤ (t-m.start)/m.stride ↔ m.instant j ≤ t := by
  rw [Nat.le_div_iff_mul_le v.positive,instant]
  omega

theorem bracket (v : m.Valid xs) (t : Nat) (ht : m.start ≤ t) (q : Nat)
    (h : m.instant q ≤ t) (here : run (live xs) (m.instant q) = m.origin q) :
    m.Contains xs t (pick m.gain ((t-m.start)/m.stride) q) := by
  rw [pick]
  split
  · next le =>
    exact bracket v t ht _ ((v.index_le ht _).mp le) (v.reachable q here)
  · next gt =>
    rw [v.index_le ht] at gt
    exact ⟨h,by omega,here⟩
termination_by (t-m.start)/m.stride-q
decreasing_by unfold advance at *; omega

theorem located (v : m.Valid xs) {t : Nat} (ht : m.start ≤ t) :
    m.Contains xs t (m.current t) := by
  apply v.bracket t ht 0
  · simpa [instant] using ht
  · simpa [instant] using v.init

theorem inside (v : m.Valid xs) {t q : Nat} (loc : m.Contains xs t q) :
    (t-m.instant q)/m.route.a.tick < m.length q := by
  rw [Nat.div_lt_iff_lt_mul v.route.law.pos]
  have e := loc.future
  rw [v.start_next] at e
  have lo := loc.past
  omega

end Valid
end Model

def emit (xs : Pic) (t : Nat) (m : Model) : List Tile :=
  if t < m.start then sparse (Blocks.simulate xs t)
  else
    let q := m.current t
    let k := t-m.instant q
    let a := m.route.a
    (m.view q (k/a.tick)).emit a (k%a.tick)

theorem emit_ok {xs : Pic} {m : Model} (v : m.Valid xs) (t : Nat) :
    Covers (emit xs t m) (run (live xs) t) := by
  unfold emit
  split
  · rw [← Blocks.simCorrect]
    exact sparse_ok (Blocks.simND _ _)
  · next late =>
    have loc := v.located (t := t) (by omega)
    have ok := (v.round (m.current t)).frames _ (v.inside loc) _
      (Nat.mod_lt (t-m.instant (m.current t)) v.route.law.pos)
    rw [Nat.mul_comm _ m.route.a.tick,Nat.div_add_mod,← loc.reached,
      ← run_add,Nat.add_sub_of_le loc.past] at ok
    exact ok

def frame (xs : Pic) (t : Nat) (m : Model) : Index.Frame :=
  let ts := emit xs t m
  (Output.board ts,size ts)

def board (xs : Pic) (t : Nat) (m : Model) := (frame xs t m).1
def population (xs : Pic) (t : Nat) (m : Model) := (frame xs t m).2

structure Sound (xs : Pic) (m : Model) : Prop where
  accepted : m.check xs = true
  full : ∀ t : Nat, run (live xs) t = board xs t m
  size : ∀ t : Nat, Population (run (live xs) t) (population xs t m)

theorem check_sound {xs : Pic} {m : Model} (ok : m.check xs = true) : Sound xs m := by
  have yes := Model.valid ok
  exact ⟨ok,fun t => (drawn (emit_ok yes t)).symm,fun t => Output.count (emit_ok yes t)⟩

#print axioms SuperCA.Geometric.Model.Valid.located
#print axioms SuperCA.Geometric.emit_ok
#print axioms SuperCA.Geometric.check_sound
end SuperCA.Geometric
