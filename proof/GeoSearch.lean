-- Independent search for a slower traveller, a periodic emitter and an
-- interaction cycle. A proposal may be wrong. The final filter checks the
-- full recurrence from generation zero using the same Model as replay.
import GeoInfer
set_option autoImplicit false
set_option maxHeartbeats 2200000
namespace SuperCA.Geometric.Search
open Region Space Region.Layer

def axes : List P := ([-1,0,1] : List Int).flatMap fun x =>
  ([-1,0,1] : List Int).filterMap fun y =>
    if x == 0 && y == 0 then none else some ⟨x,y⟩

def cut (root : Pic) (axis : P) : Option Int := do
  let values := (root.map (proj axis)).mergeSort
  let mut width := 0
  let mut boundary := 0
  for (l,r) in values.zip values.tail do
    if width < r-l then
      width := r-l
      boundary := r
  guard (16*one axis ≤ width)
  return boundary

def flight (ship : Pic) (axis : P) : Option Nat := do
  let mut row := Blocks.init ship
  for j in [:64] do
    row := Blocks.next row
    let last := Blocks.extract row (j+1)
    guard (!last.isEmpty)
    if last.length == ship.length then
      let delta := sub (Components.bounds last).low (Components.bounds ship).low
      if sameLive last (ship.map fun q => add q delta) then
        let speed := proj axis delta / one axis
        guard (0 < speed && scale speed axis == delta)
        return j+1
  none

def period (root : Pic) (u : Hints) : Option Hints := do
  let (c,a) ← u.coreAndEngine root
  guard a.test
  let cs := (rotating a c u.phases).toArray
  guard (rotation a cs)
  let h ← infer a cs u
  guard h.allowed
  return h

def project (root : Pic) (s : Nat) (axis : P) : Option Hints := do
  let boundary ← cut root axis
  let (c,ship) := root.partition fun q => decide (proj axis q < boundary)
  let p ← flight ship axis
  let mut row := Blocks.init c
  for i in [:1024/p] do
    row := Blocks.walk row p
    let time := (i+1)*p
    let last := Blocks.extract row time
    guard (!last.isEmpty && last.length ≤ 32768)
    if c.length < last.length && contains last c then
      for j in [:i+1] do
        let tick := (j+1)*p
        let phases := time/tick
        if time%tick != 0 || (last.length-c.length)%phases != 0 then continue
        let u : Hints := { (default : Hints) with start := s,axis,boundary,tick,phases }
        if let some h := period root u then return h
  none

def propose (root : Pic) (s : Nat) : Option Hints :=
  if root.isEmpty || root.length > 4096 then none else axes.findSome? (project root s)

def check (xs : Pic) (u : Hints) :=
  (u.build xs).filter fun m => m.check xs

theorem checked {xs : Pic} {u : Hints} {m : Model} (ok : check xs u = some m) :
    Sound xs m := by
  unfold check at ok
  cases e : u.build xs with
  | none => simp [e] at ok
  | some w =>
    rw [e,Option.filter] at ok
    split at ok
    · next pass => cases ok; exact check_sound pass
    · contradiction

def probe (xs root : Pic) (s : Nat) : Option Model :=
  (propose root s).bind (check xs)

theorem sound {xs root : Pic} {s : Nat} {m : Model} (ok : probe xs root s = some m) :
    Sound xs m := by
  obtain ⟨_,_,v⟩ := Option.bind_eq_some_iff.mp ok
  exact checked v

#print axioms SuperCA.Geometric.Search.sound
end SuperCA.Geometric.Search
