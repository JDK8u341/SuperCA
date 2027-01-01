-- Find a chart without storing a dense array of all earlier pictures.
-- Look for a phasewise second difference in the population trace. Rebuild
-- only the final pair of cycles for geometry and check the resulting chart.
import MixIndex
set_option autoImplicit false
set_option maxHeartbeats 2100000
namespace SuperCA.Mix.Slope
open Space Region Region.Layer
open Geometric (Pic)

def periods (sizes : Array Int) : List Nat :=
  let val := fun j => sizes.getD j 0
  ((List.range (min (sizes.size/4) 256)).map Nat.succ).filter fun p =>
    (List.range p).all fun k =>
      let i := sizes.size-1-k
      let d := val i - 2*val (i-p) + val (i-2*p)
      d > 0 && d == val (i-p) - 2*val (i-2*p) + val (i-3*p)

def coefficients (sizes : Array Int) (s p : Nat) : List Poly :=
  (List.range p).map fun i =>
    let atBase := sizes.getD (s+i) 0
    let prev := sizes.getD (s+i-p) 0
    let next := sizes.getD (s+i+p) 0
    ⟨atBase.toNat,(next-atBase).toNat,(next-2*atBase+prev).toNat⟩

def pair (xs : Pic) (s p : Nat) : Discover.Snapshots := Id.run do
  let mut row := Blocks.walk (Blocks.init xs) s
  let mut frames := #[]
  for i in [:2*p] do
    frames := frames.push (Blocks.extract row (s+i))
    row := Blocks.next row
  return frames

def fit (frames : Discover.Snapshots) (p : Nat) (c : Chart) : Option Chart := do
  let mut z := c
  for i in [:p] do
    let r := if i%2 == 0 then i/2 else p-1-i/2
    z ← Discover.infer z (Discover.atTime frames r) (Discover.atTime frames (r+p))
  return z

def support (vs : List P) (c : Chart) :=
  let ds := [⟨0,0⟩,c.u,c.v,scale (-1) c.u,scale (-1) c.v]
  (vs.filter fun v => ds.contains (sub v c.drift)).length

def probe (xs : Pic) (sizes : Array Int) (p : Nat) : Option Region.Spec := do
  let s := sizes.size-2*p
  let frames := pair xs s p
  let a := Discover.atTime frames 0
  let b := Discover.atTime frames p
  let vs := Discover.speeds a b p
  let weights := coefficients sizes s p
  let anchors := [(Discover.centre xs,s/p),(Discover.centre (Blocks.simulate xs 1),(s-1)/p),
    (Discover.centre a,0)]
  for (o,k) in anchors.eraseDups do
    let models := Discover.fitBases vs o k
    let order := models.mergeSort (fun v w => support vs v ≥ support vs w)
    for c in order.take 24 do
      if let some chart := fit frames p c then
        let w : Region.Spec := ⟨chart,s,weights⟩
        if Region.verify a (Sheet.tail w) then return w
  none

def search (xs : Pic) (budget : Nat) : Option Region.Spec := do
  let horizon := min budget 4096
  let mut row := Blocks.init xs
  let mut sizes := #[]
  for i in [:horizon] do
    if row.isEmpty || row.length > 24000 then return ← none
    let n := (Blocks.extract row i).length
    if n > 24000 then return ← none
    sizes := sizes.push (n:Int)
    let k := i+1
    if k ≥ 16 && ((k &&& (k-1)) == 0 || k == horizon) then
      for p in (periods sizes).take 6 do
        if let some w := probe xs sizes p then return w
    row := Blocks.next row
  none

-- Even the root used in the heuristic geometry fit is untrusted.
def solve (xs : Pic) (n : Nat) :=
  (search xs n).filter fun w => Region.verify (Sheet.root xs w) (Sheet.tail w)

theorem solved {xs : Pic} {n : Nat} {w : Region.Spec} (ok : solve xs n = some w) :
    SuperCA.Sound (Sheet.root xs w) (.chart (Sheet.tail w)) := by
  unfold solve at ok
  cases h : search xs n with
  | none => simp [h] at ok
  | some a =>
    rw [h,Option.filter] at ok
    split at ok
    · next check => cases ok; exact SuperCA.check_sound check
    · contradiction

#print axioms SuperCA.Mix.Slope.solved
end SuperCA.Mix.Slope
