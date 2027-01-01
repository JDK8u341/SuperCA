-- The final packets interact with the emitting core. Only the
-- detached ship is still simulated separately in this interval.
import GeoStrip
set_option autoImplicit false
set_option maxHeartbeats 2400000
namespace SuperCA.Geometric.Engine
open Space Region Region.Layer Region.Output

def only (a : Engine) (d : Int) (xs : Pic) :=
  union (move a.axis d (live a.ship)) (live xs)

def passes (a : Engine) (d : Int) (xs : Pic) :=
  let ships := trace a.ship a.tick
  let states := trace xs a.tick
  (List.range a.tick).all fun r =>
    ahead a.axis d (Index.get ships r) (Index.get states r)

theorem passes_ok {a : Engine} {d e : Int} {xs : Pic} (ok : a.passes d xs = true)
    (le : d ≤ e) (r : Nat) (hr : r < a.tick) :
    Separated a.axis (move a.axis e (atTime a.ship r)) (atTime xs r) := by
  simp only [passes,List.all_eq_true,List.mem_range] at ok
  have t := ok r hr
  simp only [trace_at _ hr] at t
  simp only [atTime,← Blocks.simCorrect]
  exact farther (ahead_ok t) le

theorem solo {a : Engine} {d e : Int} {xs ys : Pic} (mob : a.Mobile)
    (ok : a.passes d xs = true) (le : d ≤ e) (cl : Blocks.connects xs ys a.tick = true) :
    Tick a ⟨xs,[],0,some e⟩ (a.only e xs) (a.only (e+a.speed) ys) := by
  have travels (r : Nat) (hr : r ≤ a.tick) : run (a.only e xs) r =
      union (move a.axis e (atTime a.ship r)) (atTime xs r) := by
    induction r with
    | zero => rfl
    | succ r ih =>
      rw [run,ih (by omega),step_union (passes_ok ok le _ hr),move,move_step]
      rfl
  constructor
  · rw [travels _ (Nat.le_refl _),mob.ship,move_add,only,atTime,Blocks.connected cl]
  · intro r hr
    rw [travels r (by omega)]
    have pop := union_count (passes_ok ok le r hr)
      (shift_count (counted a.ship r) (scale e a.axis)) (counted xs r)
    have rows := Layout.tally ⟨xs,[],0,some e⟩ a r
    have zero : number [] r = 0 := by
      have z := counted [] r
      rw [blank] at z
      exact population_unique z ⟨[],by simp,rfl,by intro q; simp [empty]⟩
    simp only [Layout.picture,passenger,stack,blank,unitLeft,Layout.total,shiftPop,
      Option.isSome_some,ite_true,zero,Nat.zero_mul,Nat.zero_add] at rows
    exact covers rows pop

def tailAt (ts : Array Pic) (last : Pic) (i : Nat) :=
  if i < ts.size then Index.get ts i else last

def checkTail (a : Engine) (ts : Array Pic) (d : Int) (first last : Pic) :=
  equals (tailAt ts last 0) first &&
  (List.range ts.size).all fun i =>
    a.passes (d+i*a.speed) (tailAt ts last i) &&
    Blocks.connects (tailAt ts last i) (tailAt ts last (i+1)) a.tick

def tailFilm (a : Engine) (ts : Array Pic) (d : Int) : Film :=
  fun i => ⟨Index.get ts i,[],0,some (d+i*a.speed)⟩

theorem coast {a : Engine} {ts : Array Pic} {d e : Int} {first last : Pic}
    (mob : a.Mobile) (ok : a.checkTail ts d first last = true) (le : d ≤ e) :
    Clip a ts.size (a.tailFilm ts e) (a.only e first) (a.only (e+ts.size*a.speed) last) := by
  simp only [checkTail,Bool.and_eq_true,List.all_eq_true,List.mem_range] at ok
  let states := fun i : Nat => a.only (e+i*a.speed) (tailAt ts last i)
  have one (i : Nat) (hi : i < ts.size) :
      Tick a (a.tailFilm ts e i) (states i) (states (i+1)) := by
    have h := solo mob (ok.2 i hi).1 (e := e+i*a.speed) (by omega) (ok.2 i hi).2
    rw [show e+i*a.speed+a.speed = e+((i+1:Nat):Int)*a.speed by grind] at h
    dsimp only [states,tailFilm]
    rw [show Index.get ts i = tailAt ts last i by simp [tailAt,hi]]
    exact h
  have all := Clip.steps states one
  have eq := equals_ok ok.1
  simp only [states,only,eq,Int.natCast_zero,Int.zero_mul,Int.add_zero,
    show tailAt ts last ts.size = last by simp [tailAt]] at all
  exact all

#print axioms SuperCA.Geometric.Engine.coast
end SuperCA.Geometric.Engine
