-- Combinators for finite runs of ticks. Repetitions are indexed by
-- division, even if their count cannot fit in a machine integer.
import GeoOutput
set_option autoImplicit false
set_option maxHeartbeats 2500000
namespace SuperCA.Geometric
open Space Region Region.Layer Region.Output

abbrev Film := Nat → Layout

structure Clip (a : Engine) (n : Nat) (f : Film) (b c : Board) : Prop where
  wrap : run b (n*a.tick) = c
  frames : ∀ i : Nat, i < n → ∀ r : Nat, r < a.tick →
    Covers ((f i).emit a r) (run b (i*a.tick+r))

def splice (n : Nat) (f g : Film) : Film :=
  fun i => if i < n then f i else g (i-n)

def repeatFilm (m : Nat) (f : Nat → Film) : Film :=
  fun i => f (i/m) (i%m)

namespace Clip

theorem steps {a : Engine} {n : Nat} {f : Film} (state : Nat → Board)
    (ok : ∀ i : Nat, i < n → Tick a (f i) (state i) (state (i+1))) :
    Clip a n f (state 0) (state n) := by
  have reach (j : Nat) (hj : j ≤ n) : run (state 0) (j*a.tick) = state j := by
    induction j with
    | zero => rw [Nat.zero_mul]; rfl
    | succ j ih =>
      rw [Nat.succ_mul,run_add,ih (by omega),(ok j hj).wrap]
  refine ⟨reach _ (Nat.le_refl _),?_⟩
  intro i hi r hr
  rw [run_add,reach i (by omega)]
  exact (ok i hi).emit r hr

theorem append {a : Engine} {m n : Nat} {f g : Film} {b c d : Board}
    (first : Clip a m f b c) (second : Clip a n g c d) :
    Clip a (m+n) (splice m f g) b d := by
  constructor
  · rw [Nat.add_mul,run_add,first.wrap,second.wrap]
  · intro i hi r hr
    unfold splice
    split
    · exact first.frames i (by omega) r hr
    · have eq : i*a.tick+r = m*a.tick+((i-m)*a.tick+r) := by
        rw [← Nat.add_assoc,← Nat.add_mul,Nat.add_sub_of_le (by omega)]
      rw [eq,run_add,first.wrap]
      exact second.frames (i-m) (by omega) r hr

theorem many {a : Engine} {m n : Nat} (hm : 0 < m) {f : Nat → Film} (state : Nat → Board)
    (ok : ∀ j : Nat, j < n → Clip a m (f j) (state j) (state (j+1))) :
    Clip a (n*m) (repeatFilm m f) (state 0) (state n) := by
  have reach (j : Nat) (hj : j ≤ n) : run (state 0) (j*m*a.tick) = state j := by
    induction j with
    | zero => rw [Nat.zero_mul,Nat.zero_mul]; rfl
    | succ j ih =>
      rw [Nat.succ_mul,Nat.add_mul,run_add,ih (by omega),(ok j hj).wrap]
  refine ⟨reach _ (Nat.le_refl _),?_⟩
  intro i hi r hr
  have hj := (Nat.div_lt_iff_lt_mul hm).mpr hi
  have eq : i*a.tick+r = i/m*m*a.tick+(i%m*a.tick+r) := by
    rw [← Nat.add_assoc,← Nat.add_mul,Nat.mul_comm (i/m),Nat.div_add_mod]
  rw [eq,run_add,reach _ (by omega)]
  exact (ok _ hj).frames _ (Nat.mod_lt _ hm) r hr

end Clip

abbrev Rotor := Array Pic
def core (cs : Rotor) (i : Nat) : Pic := Index.get cs (i%cs.size)

structure Periodic (a : Engine) (cs : Rotor) : Prop where
  nonempty : 0 < cs.size
  source : ∀ i : Nat, a.Source (core cs i)
  spawn : ∀ i : Nat, a.Spawns (core cs i) (core cs (i+1))

def rotation (a : Engine) (cs : Rotor) :=
  0 < cs.size && (List.range cs.size).all fun i =>
    a.sourceCheck (core cs i) &&
    Blocks.connects (core cs i) (a.word ++ core cs (i+1)) a.tick

theorem core_mod (cs : Rotor) (i : Nat) : core cs (i%cs.size) = core cs i := by
  simp [core]

theorem next_mod (cs : Rotor) (i : Nat) : core cs (i%cs.size+1) = core cs (i+1) := by
  unfold core
  rw [Nat.mod_add_mod]

theorem rotation_ok {a : Engine} {cs : Rotor} (ok : rotation a cs = true) :
    Periodic a cs := by
  simp only [rotation,Bool.and_eq_true,List.all_eq_true,List.mem_range,decide_eq_true_eq] at ok
  have rep (i : Nat) := ok.2 _ (Nat.mod_lt i ok.1)
  refine ⟨ok.1,?_,?_⟩
  · intro i
    simpa only [core_mod] using Engine.source_ok (rep i).1
  · intro i
    have c := Blocks.connected (rep i).2
    rw [core_mod,Meeting.joined,next_mod] at c
    exact c

#print axioms SuperCA.Geometric.Clip.many
#print axioms SuperCA.Geometric.rotation_ok
end SuperCA.Geometric
