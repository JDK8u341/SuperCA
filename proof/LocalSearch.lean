-- Candidate generation on Chebyshev graphs of radius two and one.
-- No instance is imported. All proposals must still pass Layer.test.
import Synthesis
set_option autoImplicit false
namespace SuperCA.Components
open Region Std

abbrev Picture := List P
abbrev Pool := HashMap P Unit

-- A point is removed before expanding its 25 neighbors. There can be
-- at most 1+25*N work-list entries for N distinct live points.
def visit (adj : P → Picture) (free : Pool) (todo seen : Picture) : Nat → Picture × Pool
  | 0 => (seen,free)
  | fuel+1 =>
    match todo with
    | [] => (seen,free)
    | p::more =>
      if free.contains p then visit adj (free.erase p) (adj p ++ more) (p::seen) fuel
      else visit adj free more seen fuel

def groups (adj : P → Picture) (xs : Picture) : List Picture := Id.run do
  let mut free := HashMap.unitOfList xs
  let mut out := []
  let n := xs.length
  for p in xs do
    unless free.contains p do continue
    let (ys,next) := visit adj free [p] [] (1+25*n)
    free := next
    let m := ys.length
    if 3 ≤ m && m ≤ 512 && 2*m < n then out := ys::out
  return out.reverse

structure Box where
  low : P
  high : P
  deriving Repr, Inhabited

def Box.includePoint (b : Box) (q : P) : Box :=
  ⟨⟨min b.low.x q.x,min b.low.y q.y⟩,⟨max b.high.x q.x,max b.high.y q.y⟩⟩

def bounds (xs : Picture) : Box :=
  let p := xs.head?.getD default
  xs.foldl Box.includePoint ⟨p,p⟩

def moving (xs : Picture) (b : Box) : Nat → Picture × Box
  | 0 => (xs,b)
  | n+1 => moving (sparseStep xs) (xs.foldl Box.includePoint b) n

structure Flight where
  box : Box
  localBox : Box
  v : P
  deriving Repr, Inhabited

def select (b : Box) (p : P) : Bool :=
  b.low.x ≤ p.x && p.x ≤ b.high.x && b.low.y ≤ p.y && p.y ≤ b.high.y

def flight? (xs : Picture) (target : Pool) (period : Nat) (a : Picture) : Option Flight := do
  let before := bounds a
  guard ((xs.countP (select before)) == a.length)
  let (after,b) := moving a before period
  guard (after.length == a.length && after.all target.contains)
  let v := sub (bounds after).low before.low
  guard (v.x.natAbs ≤ period && v.y.natAbs ≤ period)
  guard (sameLive after (a.map (fun q => add q v)))
  return ⟨before,⟨sub b.low ⟨2,2⟩,add b.high ⟨2,2⟩⟩,v⟩

-- Use clearance before the finite component budget. The first hundred
-- small clusters in scan order can all belong to the growing region.
def clearance (xs a : Picture) : Int :=
  let b := bounds a
  xs.foldl (fun m q =>
    let d := max (max (b.low.x-q.x) (q.x-b.high.x)) (max (b.low.y-q.y) (q.y-b.high.y))
    if d ≤ 0 then m else if m = 0 then d else min m d) 0

def ranked (xs : Picture) (gs : List Picture) : List Picture :=
  if gs.length ≤ 32 then gs else
    let scored := gs.map (fun a => (clearance xs a,a))
    (scored.mergeSort (fun l r => decide (l.1 ≥ r.1))).map Prod.snd

def flights (adj : P → Picture) (xs ys : Picture) (period : Nat) : List Flight :=
  let target := HashMap.unitOfList ys
  let results := ((ranked xs (groups adj xs)).take 96).filterMap (flight? xs target period)
  (results.take 32).mergeSort (fun a b => decide (one a.v ≥ one b.v))

def corners (b : Box) : List P :=
  [b.low,b.high,⟨b.low.x,b.high.y⟩,⟨b.high.x,b.low.y⟩]

-- For speed < 0 the saturated negative sector begins at index -1-cap.
-- The strict inequality on the cross product costs one extra unit.
def delay (start speed cap d : Int) : Nat :=
  if speed == 0 then 0 else
    let bound := cap*d + if speed < 0 then start+1 else -start
    if bound ≤ 0 then 0 else (bound.toNat-1)/speed.natAbs+1

def plan (c : Chart) (f : Flight) : Option Layer.Cut := do
  let v := sub f.v c.drift
  let a := det v c.v
  let b := det c.u v
  let g := Nat.gcd (Nat.gcd a.natAbs b.natAbs) c.d.toNat
  let stride := c.d.toNat/g
  guard (0 < stride && stride ≤ 256)
  let lead := (corners f.localBox).foldl (fun n p =>
    let q := sub p c.origin
    max n (max (delay (det q c.v) a c.hx c.d) (delay (det c.u q) b c.hy c.d))) 0
  guard (lead ≤ 2048)
  let path : Layer.Path := ⟨f.box.low,f.box.high,stride,⟨a/g,b/g⟩,lead,false⟩
  return ⟨⟨0,0⟩,0,f.v,some path⟩

end SuperCA.Components
