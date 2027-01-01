-- Infer a relative orbit at the end of an emitted train. No counts,
-- velocities, loop lengths or positions are taken from certificates.
import GeoIndex
set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace SuperCA.Geometric.Search
open Region Space Region.Layer

def safeRise (a : Engine) : Option Nat := do
  let ws := trace a.word a.tick
  let ss := trace a.ship a.tick
  -- The closest approach over all subphases limits the duration.
  let mut bound : Option Nat := none
  for i in [:a.tick] do
    let some high := ((Index.get ws i).map (proj a.axis)).max? | none
    let some low := ((Index.get ss i).map (proj a.axis)).min? | none
    let margin := (high-low) / one a.axis + 3
    let free := (a.gap-margin) / a.velocity
    bound := some (min (bound.getD free.toNat) free.toNat)
  return (← bound)+1

structure Turn where
  before : Edge
  kept : Nat
  deriving Inhabited

def cycleAt (path : Array Turn) (split : Nat) (e : Edge) : Option Nat :=
  (List.range (path.size-split)).findSome? fun i =>
    let j := i+split
    let prior := (Index.get path j).before
    if e.outside < prior.outside && e.tip.length == prior.tip.length &&
        sameLive prior.tip e.tip then some j else none

def turns (path : Array Turn) (lead loss : Nat) :=
  let first := (Index.get path lead).before.outside
  ((path.extract lead path.size).foldl
    (fun lim e => min lim ((e.kept-1)/loss+1)) ((first-1)/loss))

def finish (a : Engine) (cs : Rotor) (u : Hints) (path : Array Turn)
    (lead : Nat) (e : Edge) : Option Hints := do
  let loop := path.size-lead
  let initial := (Index.get path lead).before.outside
  let loss := initial-e.outside
  guard (0 < loop && 0 < loss)
  let laps := turns path lead loss
  let left := initial-laps*loss
  guard (0 < laps && 0 < left && left ≤ 128)
  let total := u.rise + lead + laps*loop
  let mut b := core cs total ++ a.expand left e.tip
  for j in [:32768/a.tick] do
    guard (b.length ≤ 32768)
    b := Blocks.simulate b a.tick
    if sameLive b (core cs 0) then
      let close := j+1
      let span := total+close
      let extra := span*a.speed.toNat/a.velocity.toNat
      let inc := extra + (extra/loss)*loop
      guard (extra%loss == 0 && inc%span == 0 && inc%cs.size == 0)
      return { u with lead,loop,loss,turns := laps,close,factor := inc/span+1 }
  none

def infer (a : Engine) (cs : Rotor) (u : Hints) : Option Hints := do
  let rise ← safeRise a
  guard (rise ≤ 1000000 && rise*a.word.length ≤ 262144)
  let u := { u with rise }
  let mut path : Array Turn := #[]
  let mut split : Nat := 0
  let mut e : Edge := ⟨rise,translate a.axis (-(rise*a.velocity)) a.ship⟩
  for i in [:min 512 (32768/a.tick)] do
    if split == 0 && 0 < i && a.ship.length < e.tip.length then
      let gone := u.follower a e.outside i
      if contains e.tip gone then
        let rest := minus e.tip gone
        if ahead a.axis 0 gone rest then
          split := i
          e := {e with tip := rest}
    if 0 < split then
      if let some lead := cycleAt path split e then
        return ← finish a cs { u with detach := split } path lead e
    let temp ← borrow a e.outside e.tip 9
    path := path.push ⟨e,temp.outside⟩
    let next := translate a.axis (-a.gap) (Blocks.simulate temp.tip a.tick)
    e ← giveBack a (temp.outside+1) next 8193
  none

end SuperCA.Geometric.Search
