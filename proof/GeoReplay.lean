-- Reconstruct the small interaction templates from a checkpoint and
-- integer hints. These routines only propose a Model. Its checker does
-- not trust the reconstruction, a saved population or an inferred period.
import GeoLookup
import LocalSearch
set_option autoImplicit false
set_option maxHeartbeats 2200000
namespace SuperCA.Geometric
open Region Space Region.Layer

def translate (h : P) (d : Int) (xs : Pic) := xs.map fun q => add q (scale d h)

def minus (xs ys : Pic) : Pic :=
  let removed := Std.HashMap.unitOfList ys
  xs.filter fun q => !removed.contains q

def contains (xs ys : Pic) : Bool :=
  let full := Std.HashMap.unitOfList xs
  ys.all full.contains

structure Hints where
  start : Nat
  axis : P
  boundary : Int
  tick : Nat
  phases : Nat
  detach : Nat
  lead : Nat
  loop : Nat
  rise : Nat
  loss : Nat
  turns : Nat
  close : Nat
  factor : Nat
  deriving Inhabited, Repr

def measured (h : P) (p : Nat) (xs : Pic) :=
  let travel := sub (Components.bounds (Blocks.simulate xs p)).low (Components.bounds xs).low
  proj h travel / one h

def rotating (a : Engine) (c : Pic) : Nat → List Pic
  | 0 => []
  | j+1 => c :: rotating a (minus (Blocks.simulate c a.tick) a.word) j

def closing (a : Engine) (c : Pic) : Nat → List Pic
  | 0 => []
  | j+1 => c :: closing a (Blocks.simulate c a.tick) j

-- If the most distant outside packet can still affect the simulated
-- end during this tick, include it in the local calculation.
def borrow (a : Engine) (k : Nat) (h : Pic) : Nat → Option Edge
  | 0 => none
  | fuel+1 => do
    guard (0 < k && !h.isEmpty && h.length ≤ 4096)
    if a.bufferCheck h none then return ⟨k,h⟩
    borrow a (k-1) (a.word ++ translate a.axis a.gap h) fuel

def giveBack (a : Engine) (k : Nat) (h : Pic) : Nat → Option Edge
  | 0 => none
  | fuel+1 =>
    if contains h a.word then
      giveBack a (k+1) (translate a.axis (-a.gap) (minus h a.word)) fuel
    else some ⟨k,h⟩

namespace Hints

def allowed (u : Hints) :=
  u.start ≤ 10000000 && u.axis.x.natAbs ≤ 1 && u.axis.y.natAbs ≤ 1 &&
  (0:Int) < one u.axis && 0 < u.tick && 0 < u.phases && u.tick*u.phases ≤ 1024 &&
  0 < u.detach && u.detach ≤ u.lead && 0 < u.loop && u.lead+u.loop ≤ 512 &&
  (u.lead+u.loop)*u.tick ≤ 32768 && 0 < u.close && u.close*u.tick ≤ 32768 &&
  0 < u.rise && u.rise ≤ 1000000 && 0 < u.loss && 0 < u.turns &&
  (u.turns-1)*u.loss ≤ u.rise+u.lead+u.loop+8192 && 2 ≤ u.factor

def coreAndEngine (u : Hints) (root : Pic) : Option (Pic × Engine) := do
  guard (!root.isEmpty && root.length ≤ 4096)
  let (core,ship) := root.partition fun q => decide (proj u.axis q < u.boundary)
  guard (!core.isEmpty && !ship.isEmpty && (ship.map (proj u.axis)).min? == some u.boundary)
  let extra := minus (Blocks.simulate core (u.phases*u.tick)) core
  guard (!extra.isEmpty && extra.length%u.phases == 0)
  let sorted := extra.mergeSort fun p q => decide (proj u.axis p ≤ proj u.axis q)
  let word := sorted.take (extra.length/u.phases)
  let g := measured u.axis u.tick word
  let v := measured u.axis u.tick ship
  guard (0 < v && v < g && g.natAbs ≤ u.tick)
  return (core,⟨u.axis,u.tick,g,v,word,ship⟩)

def follower (u : Hints) (a : Engine) (k i : Nat) :=
  translate a.axis (((u.rise:Int)+i)*a.speed-k*a.gap) a.ship

def edges (u : Hints) (a : Engine) : Option (Strip × Strip) := do
  let mut lead : Strip := #[]
  let mut loop : Strip := #[]
  let mut k := u.rise
  let mut h := translate a.axis (-(u.rise*a.velocity)) a.ship
  for i in [:u.lead+u.loop] do
    if i == u.detach then
      let gone := u.follower a k i
      guard (contains h gone)
      h := minus h gone
    let localEnd ← borrow a k h 9
    let n := localEnd.outside
    let tip := localEnd.tip
    if i < u.lead then
      let merged := if i < u.detach then tip else tip ++ u.follower a n i
      lead := lead.push ⟨n,merged⟩
    else
      let reserve := (u.turns-1)*u.loss
      guard (reserve < n)
      loop := loop.push ⟨n-reserve,tip⟩
    if i+1 < u.lead+u.loop then
      let after := Blocks.simulate tip a.tick
      let next ← giveBack a (n+1) (translate a.axis (-a.gap) after) 8193
      k := next.outside
      h := next.tip
  return (lead,loop)

def build (u : Hints) (xs : Pic) : Option Model := do
  guard u.allowed
  let (c,a) ← u.coreAndEngine (Blocks.simulate xs u.start)
  let cs := (rotating a c u.phases).toArray
  let (lead,loop) ← u.edges a
  let some last := loop.back? | none
  -- Bound work on untrusted proposals before creating explicit witnesses.
  guard (last.outside ≤ 8192 && u.rise*a.word.length ≤ 262144 &&
    u.turns*u.loss*a.word.length ≤ 262144 && u.loss*a.word.length ≤ 262144)
  let entry := distinct (a.after last)
  let prelim : Route := ⟨a,cs,u.rise,u.loss,u.turns,lead,loop,entry,#[]⟩
  let w := { prelim with tail := (closing a prelim.finish u.close).toArray }
  let more := w.span 0 * a.speed.toNat / a.velocity.toNat / w.loss
  return ⟨u.start,w,more,u.factor-1⟩
end Hints
end SuperCA.Geometric
