-- The first repeated trip has the smallest gap to the moving ship.
-- The last has the fewest packets. Both bounds are attained exactly.
import GeoRoute
set_option autoImplicit false
set_option maxHeartbeats 2800000
namespace SuperCA.Geometric.Route
open Space Region Region.Layer

theorem time_step (w : Route) (x j : Nat) :
    w.time x (j+1) = w.time x j + w.loop.size := by
  rw [time,time,Nat.succ_mul]; omega

theorem fewer (w : Route) (x j : Nat) (hj : j < w.rounds x) :
    w.left x (j+1)+w.loss = w.left x j := by
  rw [left,left,← Nat.succ_mul,Nat.succ_eq_add_one,show w.rounds x-(j+1)+1=w.rounds x-j by omega]

theorem increasing {w : Route} (v : w.Valid) (j : Nat) :
    Farther (some w.lower) (some (w.relative j)) := by
  have g : 0 < w.a.gap := Int.lt_trans v.law.slow v.law.faster
  have h := Int.mul_nonneg (Int.natCast_nonneg j) (Int.add_nonneg
    (Int.mul_nonneg (Int.natCast_nonneg w.loop.size) (Int.le_of_lt v.law.slow))
    (Int.mul_nonneg (Int.natCast_nonneg w.loss) (Int.le_of_lt g)))
  simp only [Farther,relative]
  omega

theorem where_at {w : Route} (v : w.Valid) (x j : Nat) (hj : j < w.rounds x) :
    w.a.outside (some (w.relative j)) (w.left x (j+1)) 0 = some (w.atTurn x j) := by
  have m := v.turns
  unfold rounds at hj
  simp only [Engine.outside,carry,Option.map_some,Option.some.injEq,relative,lower,left,
    rounds,atTurn,time,distance,depart,chase,added,Engine.velocity]
  rw [Int.natCast_sub (show 1 ≤ w.turns by omega),
      Int.natCast_mul,Int.natCast_sub (show j+1 ≤ w.turns+x by omega)]
  simp only [Int.natCast_add,Int.natCast_mul,Int.natCast_one,Int.natCast_zero]
  grind

theorem next_at {w : Route} (v : w.Valid) (x j : Nat) (hj : j < w.rounds x) :
    w.a.outside (some (w.relative j)) (w.left x (j+1)) w.loop.size =
    some (w.atTurn x (j+1)) := by
  have h := where_at v x j hj
  simp only [Engine.outside,carry,Option.map_some,Option.some.injEq,Int.natCast_zero,
    Int.zero_mul,Int.add_zero] at h ⊢
  rw [← Int.add_assoc,h,atTurn,atTurn,time_step,distance,distance,Int.natCast_add]
  grind

theorem turn {w : Route} (v : w.Valid) (x j : Nat) (hj : j < w.rounds x) :
    Clip w.a w.loop.size (w.turning x j) (w.state x j) (w.state x (j+1)) := by
  have h := Engine.strip v.law v.rotor v.trip (increasing v j) (w.time x j) (w.left x (j+1))
  have lift : w.a.train (w.left x (j+1)) (live (w.a.expand w.loss w.entry)) =
      w.a.train (w.left x j) (live w.entry) := by
    rw [Engine.expand_ok,Engine.train,Engine.train,Engine.train,← stack_add,fewer w x j hj]
  rw [where_at v x j hj,next_at v x j hj,← time_step,lift] at h
  exact h

theorem trips {w : Route} (v : w.Valid) (x : Nat) :
    Clip w.a (w.rounds x*w.loop.size) (repeatFilm w.loop.size (w.turning x))
      (w.state x 0) (w.state x (w.rounds x)) :=
  Clip.many v.loop (w.state x) (turn v x)

theorem close_formula (w : Route) (x : Nat) :
    w.closing x = w.closing 0 + x*(w.loss+w.loop.size) := by
  unfold closing time chase rounds added
  grind

theorem length_formula (w : Route) (x : Nat) :
    w.span x = w.span 0 + x*(w.loss+w.loop.size) := by
  rw [span,span,close_formula w x,Nat.add_right_comm]

theorem farther_out {w : Route} (v : w.Valid) (x : Nat) :
    w.distance 0 (w.closing 0) ≤ w.distance x (w.closing x) := by
  have vel : 0 < w.a.velocity := Int.sub_pos.mpr v.law.faster
  have d := Int.mul_nonneg (Int.natCast_nonneg (w.added x)) (Int.le_of_lt vel)
  have m : w.closing 0 ≤ w.closing x := by rw [close_formula w x]; omega
  have m' := Int.mul_le_mul_of_nonneg_right (show (w.closing 0:Int) ≤ w.closing x by omega)
    (Int.le_of_lt v.law.slow)
  have z : w.added 0 = 0 := Nat.zero_mul _
  simp only [distance,depart,z,Int.natCast_zero,Int.zero_mul,Int.zero_add]
  omega

theorem end_match (w : Route) (x : Nat) (align : core w.cs (w.closing x) = core w.cs (w.closing 0)) :
    w.state x (w.rounds x) = w.a.only (w.distance x (w.closing x)) w.finish := by
  have nothing : w.left x (w.rounds x) = 0 := by simp [left]
  rw [state,nothing,atTurn,Engine.join,passenger,Engine.train,stack,Engine.only,finish,
      Meeting.joined,show w.time x (w.rounds x) = w.closing x by rfl,align]

theorem whole {w : Route} (v : w.Valid) (x : Nat)
    (align : core w.cs (w.closing x) = core w.cs (w.closing 0)) :
    Clip w.a (w.span x) (w.film x) (w.initial x)
      (w.a.only (w.distance x (w.span x)) (core w.cs 0)) := by
  have first := (entrance v x).append (trips v x)
  have last := Engine.coast v.law.toMobile v.tail (farther_out v x)
  rw [end_match w x align] at first
  rw [show w.distance x (w.closing x) + w.tail.size*w.a.speed = w.distance x (w.span x) by
    rw [span,distance,distance,Int.natCast_add]; grind] at last
  exact first.append last

#print axioms SuperCA.Geometric.Route.trips
#print axioms SuperCA.Geometric.Route.whole
end SuperCA.Geometric.Route
