-- Search for a stationary separator from the initial support, then call
-- two independent searchers. Gap width only orders proposals. The final
-- checker tests both entire orbits against the selected wall.
import MixSlope
set_option autoImplicit false
set_option maxHeartbeats 2400000
namespace SuperCA.Mix.Search
open Space Region Region.Layer
open Geometric (Pic)

structure Gap where
  h : P
  level : Int
  distance : Int
  deriving Inhabited, Repr

def cuts (xs : Pic) (h : P) : List Gap := Id.run do
  let values := (xs.map (proj h)).mergeSort (· ≤ ·)
  let len := values.length
  let mut result : List Gap := []
  let mut previous := values.head?.getD 0
  let width := one h
  for v in values, i in [:len] do
    let smaller := min i (len-i)
    if 20 ≤ smaller && smaller ≤ 4096 && 16*width ≤ v-previous then
      result := ⟨h,(previous+2*width+1+v)/2,(v-previous)/width⟩ :: result
    previous := v
  return result

def proposals (xs : Pic) : List Gap :=
  if xs.length < 40 || xs.length > 131072 then [] else
  let box := Components.bounds xs
  if box.low.x+80 > box.high.x && box.low.y+80 > box.high.y then [] else
  let normals := (Discover.dirs 2).filter (fun h => h.x > 0 || (h.x == 0 && h.y > 0))
  ((normals.flatMap (cuts xs)).mergeSort (fun u v => u.distance ≥ v.distance)).take 6

def proposePiece (xs : Pic) (n : Nat) : Option Piece := do
  if xs.length ≤ 512 then
    if let some m := Geometric.Search.solve xs (min n 8192) then return .clock m
  if let some w := Slope.search xs n then return .chart w
  none

def propose (xs : Pic) (n : Nat) (g : Gap) : Option Model := do
  let cut : Cut := ⟨g.h,g.level,⟨0,0⟩,none⟩
  let a := top cut xs
  let b := rest cut xs
  if a.length ≤ b.length then
    let u ← proposePiece a n
    return ⟨g.h,g.level,u,← proposePiece b n⟩
  else
    let v ← proposePiece b n
    return ⟨g.h,g.level,← proposePiece a n,v⟩

structure Witness (xs : Pic) where
  model : Model
  valid : Sound xs model

def attempt (xs : Pic) (n : Nat) (g : Gap) : Option (Witness xs) := do
  let m ← propose xs n g
  if h : m.check xs = true then return ⟨m,check_sound h⟩ else none

def scan (xs : Pic) (n : Nat) : Option (Witness xs) :=
  if n < 64 then none else (proposals xs).findSome? (attempt xs n)

def solve (xs : Pic) (n : Nat) : Option Model := (scan xs n).map Witness.model

theorem solved {xs : Pic} {n : Nat} {m : Model} (ok : solve xs n = some m) :
    Sound xs m := by
  obtain ⟨a,_,rfl⟩ := Option.map_eq_some_iff.mp ok
  exact a.valid

abbrev Read := Nat → Index.Frame
def seek (xs : Pic) (n : Nat) : Option Read :=
  (solve xs n).map fun m => (load xs m 255).value

theorem seek_sound {xs : Pic} {n : Nat} {r : Read} (ok : seek xs n = some r)
    (t : Nat) : run (live xs) t = (r t).1 ∧ Population (run (live xs) t) (r t).2 := by
  obtain ⟨_,h,rfl⟩ := Option.map_eq_some_iff.mp ok
  exact load_sound (solved h) 255 t

#print axioms SuperCA.Mix.Search.solved
#print axioms SuperCA.Mix.Search.seek_sound
end SuperCA.Mix.Search
