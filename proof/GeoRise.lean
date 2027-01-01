-- A slower traveller starts farther away after every return. The
-- relative gap at the last free tick is independent of that distance.
import GeoClip
set_option autoImplicit false
set_option maxHeartbeats 2400000
namespace SuperCA.Geometric.Engine
open Space Region Region.Layer

def relative (a : Engine) (d : Option Int) (k : Nat) := carry d (-(k*a.gap))

def join (a : Engine) (d : Option Int) (c : Pic) (b : Board) :=
  union (passenger a.axis d (live a.ship)) (union b (live c))

theorem uncarry (a : Engine) (d : Option Int) (k : Nat) :
    carry (a.relative d k) (k*a.gap) = d := by
  cases d <;> simp [relative,carry] <;> omega

theorem advance {a : Engine} {c c' tip : Pic} {k : Nat} {d : Option Int}
    (law : a.Law) (hc : a.Source c) (spawn : a.Spawns c c')
    (safeTip : a.Buffer tip (a.relative d k))
    (base : k = 0 → tip = [] ∧ Farther (some 0) (a.relative d k)) :
    Tick a ⟨c,tip,k,d⟩ (a.join d c (a.train k (live tip)))
      (a.join (carry d a.speed) c' (a.emerged tip k)) := by
  have e := tick_ok law.toMobile spawn (safe law hc safeTip base)
  rw [split_scene,locate,uncarry,← carry_add,uncarry] at e
  exact e

def velocity (a : Engine) := a.gap-a.speed

def origin (a : Engine) (x i : Nat) : Option Int :=
  some (x*a.velocity+i*a.speed)

def riseState (a : Engine) (cs : Rotor) (x i : Nat) :=
  a.join (a.origin x i) (core cs i) (a.train i empty)

def riseFilm (a : Engine) (cs : Rotor) (x : Nat) : Film :=
  fun i => ⟨core cs i,[],i,a.origin x i⟩

theorem first (a : Engine) (cs : Rotor) (x : Nat) :
    a.riseState cs x 0 = a.join (some (x*a.velocity)) (core cs 0) empty := by
  simp [riseState,origin,train,stack]

theorem add_word (a : Engine) (n : Nat) :
    a.emerged [] n = a.train (n+1) empty := by
  rw [emerged,blank,unitLeft,train,train,stack_add,stack,stack]
  rw [show move a.axis a.gap empty = empty by rfl,unitLeft]

theorem rise {a : Engine} {cs : Rotor} {n : Nat} (law : a.Law) (rot : Periodic a cs)
    (gap : a.Buffer [] (some ((1-(n:Int))*a.velocity))) (x : Nat) :
    Clip a (n+x) (a.riseFilm cs x) (a.riseState cs x 0) (a.riseState cs x (n+x)) := by
  apply Clip.steps (a.riseState cs x)
  intro i hi
  have pos : 0 < a.velocity := Int.sub_pos.mpr law.faster
  have far : Farther (some ((1-(n:Int))*a.velocity)) (a.relative (a.origin x i) i) := by
    simp only [origin,relative,carry,Option.map_some,Farther]
    have b := Int.mul_le_mul_of_nonneg_right (show 1-(n:Int) ≤ (x:Int)-i by omega)
      (Int.le_of_lt pos)
    unfold velocity at *
    grind
  have start : i = 0 → ([] : Pic) = [] ∧ Farther (some 0) (a.relative (a.origin x i) i) := by
    rintro rfl
    simpa [origin,relative,carry,Farther] using
      Int.mul_nonneg (Int.natCast_nonneg x) (Int.le_of_lt pos)
  have m := advance law (rot.source i) (rot.spawn i) (gap.later far) start
  have stepOrigin : carry (a.origin x i) a.speed = a.origin x (i+1) := by
    simp only [origin,carry,Option.map_some,Option.some.injEq,Int.natCast_succ]
    grind
  rw [add_word,stepOrigin] at m
  exact m

#print axioms SuperCA.Geometric.Engine.rise
end SuperCA.Geometric.Engine
