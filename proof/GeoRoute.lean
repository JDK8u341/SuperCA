-- A complete itinerary for a family of rounds. x counts the extra
-- trips through the return path, not the elapsed generation.
import GeoCoast
set_option autoImplicit false
set_option maxHeartbeats 2500000
namespace SuperCA.Geometric
open Space Region Region.Layer

structure Route where
  a : Engine
  cs : Rotor
  rise : Nat
  loss : Nat
  turns : Nat
  lead : Strip
  loop : Strip
  entry : Pic
  tail : Array Pic
  deriving Inhabited

namespace Route

def added (w : Route) (x : Nat) := x*w.loss
def chase (w : Route) (x : Nat) := w.rise+w.added x
def rounds (w : Route) (x : Nat) := w.turns+x
def time (w : Route) (x j : Nat) := w.chase x + w.lead.size + j*w.loop.size
def closing (w : Route) (x : Nat) := w.time x (w.rounds x)
def span (w : Route) (x : Nat) := w.closing x + w.tail.size

def depart (w : Route) (x : Nat) : Int := w.added x * w.a.velocity
def distance (w : Route) (x i : Nat) : Int := w.depart x + i*w.a.speed
def atTurn (w : Route) (x j : Nat) := w.distance x (w.time x j)
def left (w : Route) (x j : Nat) := (w.rounds x-j)*w.loss
def lower (w : Route) : Int :=
  ((w.rise:Int)+w.lead.size)*w.a.speed - (w.turns-1:Nat)*w.loss*w.a.gap
def relative (w : Route) (j : Nat) : Int :=
  w.lower + j*(w.loop.size*w.a.speed+w.loss*w.a.gap)

def shifted (w : Route) (d : Int) : Pic :=
  w.a.ship.map fun q => add q (scale d w.a.axis)
def first (w : Route) : Pic :=
  w.a.expand w.rise (w.shifted (-(w.rise*w.a.velocity)))
def split (w : Route) : Pic :=
  w.shifted (((w.rise:Int)+w.lead.size)*w.a.speed) ++ w.a.expand (w.turns*w.loss) w.entry
def finish (w : Route) : Pic := w.entry ++ core w.cs (w.closing 0)

def test (w : Route) :=
  0 < w.rise && 0 < w.loss && 0 < w.turns && 0 < w.loop.size &&
  w.a.test && rotation w.a w.cs &&
  w.a.bufferCheck [] (some ((1-(w.rise:Int))*w.a.velocity)) &&
  w.a.checkStrip w.lead none w.first w.split &&
  w.a.checkStrip w.loop (some w.lower) (w.a.expand w.loss w.entry) w.entry &&
  w.a.checkTail w.tail (w.distance 0 (w.closing 0)) w.finish (core w.cs 0)

structure Valid (w : Route) : Prop where
  rise : 0 < w.rise
  loss : 0 < w.loss
  turns : 0 < w.turns
  loop : 0 < w.loop.size
  law : w.a.Law
  rotor : Periodic w.a w.cs
  gap : w.a.Buffer [] (some ((1-(w.rise:Int))*w.a.velocity))
  opening : w.a.checkStrip w.lead none w.first w.split = true
  trip : w.a.checkStrip w.loop (some w.lower) (w.a.expand w.loss w.entry) w.entry = true
  tail : w.a.checkTail w.tail (w.distance 0 (w.closing 0)) w.finish (core w.cs 0) = true

theorem valid {w : Route} (ok : w.test = true) : w.Valid := by
  simp only [test,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨r,l⟩,n⟩,b⟩,a⟩,c⟩,g⟩,h⟩,p⟩,t⟩ := ok
  exact ⟨r,l,n,b,Engine.test_ok a,rotation_ok c,Engine.buffer_ok g,h,p,t⟩

def initial (w : Route) (x : Nat) := w.a.only (w.depart x) (core w.cs 0)
def state (w : Route) (x j : Nat) :=
  w.a.join (some (w.atTurn x j)) (core w.cs (w.time x j)) (w.a.train (w.left x j) (live w.entry))

def rising (w : Route) (x : Nat) := w.a.riseFilm w.cs (w.added x)
def opening (w : Route) (x : Nat) :=
  w.a.stripFilm w.cs w.lead (w.chase x) (w.added x) none
def turning (w : Route) (x j : Nat) :=
  w.a.stripFilm w.cs w.loop (w.time x j) (w.left x (j+1)) (some (w.relative j))
def ending (w : Route) (x : Nat) := w.a.tailFilm w.tail (w.distance x (w.closing x))

def film (w : Route) (x : Nat) : Film :=
  splice (w.closing x)
    (splice (w.chase x+w.lead.size)
      (splice (w.chase x) (w.rising x) (w.opening x))
      (repeatFilm w.loop.size (w.turning x)))
    (w.ending x)

theorem start_ok (w : Route) (x : Nat) : w.a.riseState w.cs (w.added x) 0 = w.initial x := by
  rw [Engine.first,Engine.join,unitLeft,passenger]
  rfl

theorem lift (a : Engine) (n : Nat) (d : Int) (b : Board) :
    a.train n (union (move a.axis d (live a.ship)) b) =
      union (move a.axis (n*a.gap+d) (live a.ship)) (a.train n b) := by
  rw [Engine.train,stack_extra,move_add,Engine.train]

theorem at_split (w : Route) (x : Nat) :
    w.a.join (w.a.outside none (w.added x) 0) (core w.cs (w.chase x))
        (w.a.train (w.added x) (live w.first)) =
      w.a.riseState w.cs (w.added x) (w.chase x) := by
  have ship : (w.added x:Int)*w.a.gap +
      ((w.rise:Int)*w.a.gap + -(w.rise*w.a.velocity)) =
      w.added x*w.a.velocity + w.chase x*w.a.speed := by
    simp only [chase,Engine.velocity,Int.natCast_add]
    grind
  have init : live w.first = union
      (move w.a.axis (w.rise*w.a.gap + -(w.rise*w.a.velocity)) (live w.a.ship))
      (w.a.train w.rise empty) := by
    rw [first,Engine.expand_ok,shifted,live_map,← lift,unitRight]
    rfl
  rw [Engine.join,show w.a.outside none (w.added x) 0 = none by rfl,
      passenger,unitLeft,init,lift,ship,uassoc,Engine.riseState,Engine.join,Engine.origin,passenger]
  rw [Engine.train,Engine.train,Engine.train,← stack_add,
      show w.added x+w.rise = w.chase x from Nat.add_comm _ _]

theorem after_split (w : Route) (x : Nat) :
    w.a.join (w.a.outside none (w.added x) w.lead.size)
      (core w.cs (w.chase x+w.lead.size)) (w.a.train (w.added x) (live w.split)) =
    w.state x 0 := by
  have ship : (w.added x:Int)*w.a.gap + ((w.rise:Int)+w.lead.size)*w.a.speed =
      w.atTurn x 0 := by
    simp only [atTurn,distance,time,depart,chase,Engine.velocity,
      Int.natCast_add,Nat.zero_mul,Nat.add_zero]
    grind
  have k : w.added x+w.turns*w.loss = w.left x 0 := by
    simp [added,left,rounds,Nat.add_mul,Nat.add_comm]
  rw [Engine.join,show w.a.outside none (w.added x) w.lead.size = none by rfl,
      passenger,unitLeft,split,Meeting.joined,shifted,live_map,Engine.expand_ok]
  change union (w.a.train (w.added x) (union (move _ _ _) _)) _ = _
  rw [lift,ship,uassoc,state,Engine.join,passenger,
    Engine.train,Engine.train,Engine.train,← stack_add,k,time,Nat.zero_mul,Nat.add_zero]

theorem entrance {w : Route} (v : w.Valid) (x : Nat) :
    Clip w.a (w.chase x+w.lead.size) (splice (w.chase x) (w.rising x) (w.opening x))
      (w.initial x) (w.state x 0) := by
  have a := Engine.rise v.law v.rotor v.gap (w.added x)
  have b := Engine.strip v.law v.rotor v.opening (same_distance _) (w.chase x) (w.added x)
  rw [start_ok] at a
  rw [at_split,after_split] at b
  exact a.append b

#print axioms SuperCA.Geometric.Route.entrance
end Route
end SuperCA.Geometric
