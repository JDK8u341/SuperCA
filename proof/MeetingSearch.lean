-- Search uses only snapshots and a horizon. Every output is validated
-- from the input cells, independently of the support estimates below.
import MeetingFile
import Discover
set_option autoImplicit false
set_option maxHeartbeats 2200000
namespace SuperCA.Meeting.Search
open Region Space Region.Layer Components

def cut (f : Flight) : Cut :=
  ⟨⟨0,0⟩,0,f.v,some ⟨f.box.low,f.box.high,1,⟨0,0⟩,0,false⟩⟩

def room (h : P) (a b : Picture) : Int :=
  ((a.map (proj h)).min?.getD 0) - ((b.map (proj h)).max?.getD 0) - 2*one h

-- For each approaching direction, find the first cycle for which the
-- two phase envelopes can share a neighbourhood. Take the latest lower
-- bound. The checker will verify the actual supporting inequalities.
def delay (a b : Picture) (da db : P) (p : Nat) : Nat × P :=
  let stages := (Discover.history a p).zip (Discover.history b p)
  (Discover.dirs 2).foldl (fun best h =>
    let closing := proj h db - proj h da
    if closing ≤ 0 then best else
    let margin := (stages.map (fun z => room h z.1 z.2)).min?.getD 0
    if margin ≤ 0 then best else
    let n := 1+(margin.toNat-1)/closing.toNat
    if best.1 < n then (n,h) else best) (0,⟨1,0⟩)

-- The joint packet can settle to the empty board as well.
def settle (p : Nat) (fallback : P) (cells : Picture) (j : Nat) : Nat → Option (Nat × P)
  | 0 => none
  | fuel+1 =>
    if cells.isEmpty then some (j,fallback) else
    if cells.length > 65536 then none else
    let next := march cells p
    let d := sub (bounds next).low (bounds cells).low
    if cells.length == next.length && Discover.inside d p &&
        sameLive next (cells.map fun q => add q d) then some (j,d)
    else settle p fallback next (j+1) fuel

def propose (seed now following : Picture) (s p : Nat) (f g : Flight) : List Model :=
  if f.v == g.v then [] else
  let first := cut f
  let second := cut g
  let a := top first now
  let b := top second (rest first now)
  let body := rest second (rest first now)
  if a.isEmpty || b.isEmpty || body.isEmpty then [] else
  let (m,q) := delay a b f.v g.v p
  let entry := distinct (moved a f.v m ++ moved b g.v m)
  match settle p f.v (march entry p) 1 (min 32 (8192/p)) with
  | none => []
  | some (span,velocity) =>
    let normals := (Discover.dirs 2).filter fun h =>
      gap h 0 a body && gap h 0 b body
    if normals.isEmpty then [] else
    (Discover.fitParts seed now following s p [f,g]).flatMap fun c =>
      let axes := normals.filter fun h =>
        Job.rate c h ≤ min (proj h f.v) (min (proj h g.v) (proj h velocity))
      if axes.isEmpty then [] else
      let chart : Spec := ⟨c,s,rows (weigh c) (distinct body) p⟩
      axes.map fun h => ⟨⟨m,span,h,q,velocity,first,second⟩,chart⟩

abbrev Batch := Unit → List Model

def pairs (seed now following : Picture) (s p : Nat) (adj : P → Picture) : List Batch :=
  let fs := (flights adj now following p).take 4
  fs.zipIdx.flatMap fun (f,i) =>
    (fs.drop (i+1)).map fun g => fun _ => propose seed now following s p f g

def batches (xs : Picture) (horizon : Nat) : List Batch :=
  let obs := Discover.observe xs horizon
  ((Discover.candidates obs).take 6).flatMap fun p =>
    let s := horizon-2*p
    let a := Discover.atTime obs s
    let b := Discover.atTime obs (s+p)
    if p > 512 || a.length > 24000 || b.length > 42000 then [] else
      pairs xs a b s p near ++ pairs xs a b s p sites

def pool (xs : Picture) (horizon : Nat) :=
  (batches xs horizon).flatMap (fun f => f ())

def solve (xs : Picture) (horizon : Nat) : Option Model :=
  (batches xs horizon).findSome? fun b => (b ()).find? (Meeting.check xs)

theorem order (xs : Picture) (bs : List Batch) :
    (bs.findSome? fun b => (b ()).find? (Meeting.check xs)) =
      (bs.flatMap (fun f => f ())).find? (Meeting.check xs) := by
  induction bs with
  | nil => rfl
  | cons f fs ih =>
    rw [List.findSome?_cons,List.flatMap_cons,List.find?_append]
    cases List.find? (Meeting.check xs) (f ()) with
    | some w => rfl
    | none => exact ih

theorem sound {xs : Picture} {n : Nat} {w : Model} (h : solve xs n = some w) :
    Meeting.Sound xs w := by
  rw [solve,order] at h
  exact Meeting.check_sound (List.find?_some h)

theorem complete (xs : Picture) (n : Nat) :
    solve xs n = none ↔ ∀ w ∈ pool xs n, Meeting.check xs w ≠ true := by
  rw [solve,order,pool,List.find?_eq_none]

#print axioms SuperCA.Meeting.Search.sound
#print axioms SuperCA.Meeting.Search.complete
end SuperCA.Meeting.Search
