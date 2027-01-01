-- A geometric orbit contains arbitrarily long, arbitrarily late copies
-- of the very same rising population profile. No bounded prefix of counts
-- can tell us how much longer that profile will last.
import GeoIndex
set_option autoImplicit false
set_option maxHeartbeats 2800000
namespace SuperCA.Geometric
open Space Region Region.Layer Region.Output

def Sawtooth (b : Board) : Prop :=
  ∃ (p : Nat) (f : Nat → Nat), 0 < p ∧ (∀ i, i/p ≤ f i) ∧
    ∀ T H : Nat, ∃ s, T ≤ s ∧ ∀ i, i ≤ H → Population (run b (s+i)) (f i)

def roundNo (gain : Nat) : Nat → Nat
  | 0 => 0
  | k+1 => advance gain (roundNo gain k)

theorem round_le (g k : Nat) : k ≤ roundNo g k := by
  induction k with
  | zero => exact Nat.zero_le _
  | succ k ih => rw [roundNo,advance]; omega

theorem doubling {g : Nat} (pos : 0 < g) (k : Nat) :
    2^k ≤ roundNo g k + 1 := by
  induction k with
  | zero => simp [roundNo]
  | succ k ih =>
    rw [Nat.pow_succ,roundNo,advance]
    have := Nat.le_mul_of_pos_right (roundNo g k) pos
    omega

def profile (w : Route) (t : Nat) :=
  (w.a.riseFilm w.cs 0 (t/w.a.tick)).total w.a (t%w.a.tick)

theorem word_pos {a : Engine} (law : a.Law) {r : Nat} (hr : r < a.tick) :
    0 < number a.word r := by
  obtain ⟨q,hq⟩ := law.present r hr
  rw [atTime,← Blocks.simCorrect,live_spec] at hq
  exact List.length_pos_of_mem hq

theorem rising {w : Route} (ok : w.Valid) (t : Nat) :
    t/w.a.tick ≤ profile w t := by
  have hp := word_pos ok.law (Nat.mod_lt t ok.law.pos)
  have := Nat.le_mul_of_pos_right (t/w.a.tick) hp
  simp only [profile,Engine.riseFilm,Layout.total]
  omega

def Model.epoch (m : Model) (j : Nat) := m.instant (roundNo m.gain j)
def Model.free (m : Model) (j : Nat) :=
  m.route.chase (m.extension (roundNo m.gain j)) * m.route.a.tick

namespace Model.Valid
variable {m : Model} {xs : Pic}

theorem has_return (v : m.Valid xs) (j : Nat) :
    run (live xs) (m.instant (roundNo m.gain j)) = m.origin (roundNo m.gain j) := by
  induction j with
  | zero => simpa [roundNo,instant] using v.init
  | succ j ih => exact v.reachable _ ih

theorem shared (v : m.Valid xs) (j : Nat) {t : Nat} (ht : t < m.free j) :
    Population (run (live xs) (m.epoch j+t)) (profile m.route t) := by
  have room := (Nat.div_lt_iff_lt_mul v.route.law.pos).mpr ht
  let x := m.route.added (m.extension (roundNo m.gain j))
  have rise := Engine.rise v.route.law v.route.rotor v.route.gap x
  have h := Output.count (rise.frames _ room _ (Nat.mod_lt t v.route.law.pos))
  rw [Nat.mul_comm _ m.route.a.tick,Nat.div_add_mod,(Layout.tally ..).len] at h
  rw [epoch,run_add,v.has_return,origin,← Route.start_ok]
  exact h

theorem fresh (v : m.Valid xs) (j t : Nat) (ht : t ≤ roundNo m.gain j) :
    Population (run (live xs) (m.instant (roundNo m.gain j)+t)) (profile m.route t) := by
  have hx : roundNo m.gain j ≤ m.route.added (m.extension (roundNo m.gain j)) :=
    Nat.le_trans (Nat.le_mul_of_pos_right _ v.extra) (Nat.le_mul_of_pos_right _ v.route.loss)
  have h := Nat.le_mul_of_pos_right
    (m.route.chase (m.extension (roundNo m.gain j))) v.route.law.pos
  have pos := v.route.rise
  apply v.shared
  unfold free
  unfold Route.chase at h ⊢
  omega

theorem peaks (v : m.Valid xs) : Sawtooth (live xs) := by
  refine ⟨_,_,v.route.law.pos,rising v.route,fun T H => ?_⟩
  let j := T+H
  have eq : T+H ≤ roundNo m.gain j := round_le _ _
  have := Nat.le_mul_of_pos_right (roundNo m.gain j) v.positive
  exact ⟨m.instant (roundNo m.gain j),by unfold instant; omega,fun i hi => v.fresh j i (by omega)⟩

end Model.Valid

theorem peaks {m : Model} {xs : Pic} (ok : Sound xs m) :
    Sawtooth (live xs) := (Model.valid ok.accepted).peaks

#print axioms SuperCA.Geometric.doubling
#print axioms SuperCA.Geometric.peaks
end SuperCA.Geometric
