-- The first interval is D ticks. A return numbered q starts at
-- checkpoint + q*D*tick. Its successor is q + (1 + q*gain), so each
-- round is longer than its predecessor by the factor gain+1.
import GeoRound
set_option autoImplicit false
set_option maxHeartbeats 3200000
namespace SuperCA.Geometric
open Space Region Region.Layer

structure Model where
  start : Nat
  route : Route
  extra : Nat
  gain : Nat
  deriving Inhabited

def advance (gain q : Nat) := q+(1+q*gain)

namespace Model

def stride (m : Model) := m.route.span 0 * m.route.a.tick
def instant (m : Model) (q : Nat) := m.start + q*m.stride
def extension (m : Model) (q : Nat) := q*m.extra
def origin (m : Model) (q : Nat) := m.route.initial (m.extension q)
def length (m : Model) (q : Nat) := m.route.span (m.extension q)
def view (m : Model) (q : Nat) := m.route.film (m.extension q)
def delta (m : Model) := m.extra * (m.route.loss+m.route.loop.size)

def check (m : Model) (xs : Pic) :=
  0 < m.extra && 0 < m.gain && m.route.test &&
  Blocks.connects xs (m.route.a.ship ++ core m.route.cs 0) m.start &&
  m.delta == m.gain * m.route.span 0 && m.delta % m.route.cs.size == 0 &&
  (m.extra:Int) * m.route.loss * m.route.a.velocity ==
    (m.route.span 0:Int) * m.route.a.speed

structure Valid (m : Model) (xs : Pic) : Prop where
  extra : 0 < m.extra
  gain : 0 < m.gain
  route : m.route.Valid
  init : run (live xs) m.start = m.origin 0
  interval : m.delta = m.gain * m.route.span 0
  align : m.delta % m.route.cs.size = 0
  travel : (m.extra:Int) * m.route.loss * m.route.a.velocity =
    (m.route.span 0:Int) * m.route.a.speed

theorem valid {m : Model} {xs : Pic} (ok : m.check xs = true) : m.Valid xs := by
  simp only [check,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at ok
  obtain ⟨⟨⟨⟨⟨⟨x,g⟩,a⟩,b⟩,e⟩,f⟩,d⟩ := ok
  refine ⟨x,g,Route.valid a,?_,e,f,d⟩
  rw [Blocks.connected b,Meeting.joined]
  simp only [origin,extension,Nat.zero_mul,Route.initial,Engine.only,
    Route.depart,Route.added,Int.natCast_zero,Int.zero_mul,move_zero]

namespace Valid
variable {m : Model} {xs : Pic}

theorem span_pos (v : m.Valid xs) : 0 < m.route.span 0 := by
  have h := v.route.rise
  unfold Route.span Route.closing Route.time Route.chase
  omega

theorem positive (v : m.Valid xs) : 0 < m.stride :=
  Nat.mul_pos v.span_pos v.route.law.pos

theorem aligned (v : m.Valid xs) (q : Nat) :
    core m.route.cs (m.route.closing (m.extension q)) =
    core m.route.cs (m.route.closing 0) := by
  have eq : m.extension q * (m.route.loss+m.route.loop.size) = q*m.delta := by
    rw [extension,delta,Nat.mul_assoc]
  have zero : q*m.delta % m.route.cs.size = 0 := by
    rw [Nat.mul_mod,v.align,Nat.mul_zero,Nat.zero_mod]
  rw [Route.close_formula,eq,core,core,Nat.add_mod,zero,Nat.add_zero,Nat.mod_mod]

theorem units (v : m.Valid xs) (q : Nat) :
    m.length q = (1+q*m.gain)*m.route.span 0 := by
  rw [length,Route.length_formula,extension,Nat.mul_assoc]
  change m.route.span 0 + q*m.delta = _
  rw [v.interval,Nat.add_mul,Nat.one_mul,Nat.mul_assoc]

theorem start_next (v : m.Valid xs) (q : Nat) :
    m.instant (advance m.gain q) = m.instant q + m.length q * m.route.a.tick := by
  rw [instant,instant,v.units,advance,stride]
  grind

theorem span_next (v : m.Valid xs) (q : Nat) :
    m.length (advance m.gain q) = (m.gain+1)*m.length q := by
  rw [v.units,v.units,advance]
  grind

theorem ship_position (v : m.Valid xs) (q : Nat) :
    m.route.depart (m.extension q) = q*(m.route.span 0:Int) * m.route.a.speed := by
  simp only [Route.depart,Route.added,extension,Int.natCast_mul]
  rw [Int.mul_assoc (q:Int),Int.mul_assoc (q:Int),v.travel,Int.mul_assoc (q:Int)]

theorem round (v : m.Valid xs) (q : Nat) :
    Clip m.route.a (m.length q) (m.view q) (m.origin q) (m.origin (advance m.gain q)) := by
  have step := Route.whole v.route _ (v.aligned q)
  have endEq : m.route.distance (m.extension q) (m.length q) =
      m.route.depart (m.extension (advance m.gain q)) := by
    rw [Route.distance,v.ship_position,v.ship_position,v.units,advance]
    simp only [Int.natCast_add,Int.natCast_mul,Int.natCast_one]
    grind
  change Clip m.route.a (m.length q) (m.view q) (m.origin q)
    (m.route.a.only (m.route.distance (m.extension q) (m.length q)) _) at step
  rw [endEq] at step
  exact step

theorem reachable (v : m.Valid xs) (q : Nat)
    (h : run (live xs) (m.instant q) = m.origin q) :
    run (live xs) (m.instant (advance m.gain q)) = m.origin (advance m.gain q) := by
  rw [v.start_next,run_add,h,(v.round q).wrap]

end Valid
end Model
#print axioms SuperCA.Geometric.Model.Valid.round
#print axioms SuperCA.Geometric.Model.Valid.span_next
end SuperCA.Geometric
