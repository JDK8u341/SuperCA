-- Independent proposal generator. Position, orientation, source drift,
-- the number of streams and their velocity vectors all come from cells.
import LinearIndex
set_option autoImplicit false
set_option maxHeartbeats 1600000
namespace SuperCA.Linear.Search
open Region Space Region.Layer Components Fleet

-- A batch may contain only one connected component. Do not apply the
-- small-outlier threshold used by the chart search.
def clusters (xs : Picture) : List Picture := Id.run do
  let mut free := Std.HashMap.unitOfList xs
  let mut out := []
  for p in xs do
    unless free.contains p do continue
    let (cs,next) := visit near free [p] [] (1 + 25*xs.length)
    free := next
    out := cs :: out
  return out

def insert (a : Part) : List Part → List Part
  | [] => [a]
  | b::bs =>
    if a.delta == b.delta then { b with cells := a.cells ++ b.cells } :: bs
    else b :: insert a bs

-- Recover the physical translation from the bounding boxes, then
-- require an exact whole-set match. Zero is a valid debris velocity.
def velocity (p : Nat) (v : P) (xs : Picture) : Option Part := do
  let ys := Blocks.simulate xs p
  guard (!xs.isEmpty && xs.length == ys.length)
  let d := sub (bounds ys).low (bounds xs).low
  guard (v != d && sameLive ys (xs.map fun q => add q d))
  return ⟨sub d v,xs.map fun q => sub q v⟩

def batch (p : Nat) (v : P) (xs : Picture) : Option (List Part) := do
  guard (!xs.isEmpty && xs.length ≤ 512)
  if let some whole := velocity p v xs then return [whole]
  let parts ← (clusters xs).mapM (velocity p v)
  return parts.foldr insert []

def fixed (root last : Picture) (s p : Nat) : List Linear.Model :=
  let here := Std.HashMap.unitOfList root
  let extra := last.filter fun q => !here.contains q
  if last.length != root.length+extra.length then [] else
    match batch p ⟨0,0⟩ extra with
    | some es => [⟨s,p,⟨0,0⟩,root,[],es⟩]
    | none => []

-- Try every gap in the projection before the rearmost cell that
-- cannot be assigned to a ship or to the stationary background.
def cuts (v : P) (still loose : Picture) : List Int :=
  let back := ((loose.map (proj v)).min?).getD 0
  let values := ((still.map (proj v)).mergeSort (fun x y => decide (x ≥ y))).eraseDups
  let gaps := (values.zip values.tail).filterMap fun (x,y) =>
    if x ≤ back && y + 2*one v < x then some x else none
  (gaps ++ values.getLast?.toList).take 16

def moving (still loose : Picture) (ships : List Part) (last : Picture)
    (s p : Nat) (v : P) : List Linear.Model := Id.run do
  let target := Std.HashMap.unitOfList last
  let mut out := []
  for level in cuts v still loose do
    let (head,rest) := still.partition fun q => decide (level ≤ proj v q)
    unless head.all (fun q => target.contains (add q v)) do continue
    let others := Fleet.push ⟨0,0⟩ rest ships
    let covered := Std.HashMap.unitOfList ((head.map (fun q => add q v)) ++ Fleet.listed 1 others)
    let extra := last.filter fun q => !covered.contains q
    let some es := batch p v extra | continue
    let relative := others.map fun a => { a with delta := sub a.delta v }
    out := ⟨s,p,v,head,relative,es⟩ :: out
  return out.reverse

def drifting (root last : Picture) (s p : Nat) : List Linear.Model :=
  let target := Std.HashMap.unitOfList last
  let vs := (Fleet.velocities p).filter fun d => d != ⟨0,0⟩
  let unseen := root.filter fun q => !target.contains q
  let (ships,loose) := unseen.partition fun q => vs.any fun d => target.contains (add q d)
  match loose with
  | [] => []
  | anchor::_ =>
    let candidates := last.filterMap fun q =>
      let v := sub q anchor
      if v.x.natAbs ≤ p && v.y.natAbs ≤ p &&
          loose.all (fun a => target.contains (add a v)) then some v else none
    if candidates.isEmpty then [] else
      let still := loose ++ root.filter target.contains
      let gs := Fleet.divide (Index.compact last).value ships vs
      (candidates.take 16).flatMap (moving still loose gs last s p)

def propose (root : Picture) (s p : Nat) : List Linear.Model :=
  let last := Blocks.simulate root p
  if last.length ≤ root.length || root.length+512 < last.length then []
  else if root.all (Std.HashMap.unitOfList last).contains then fixed root last s p
  else drifting root last s p

def periods : List Nat :=
  [60,30,120,288,4,8,12,16,20,24,32,36,40,48,56,64,72,80,90,96,100,128,144,160,180,192,240]

def tryPeriods (xs root : Picture) (s : Nat) : List Nat → Option Linear.Model
  | [] => none
  | p::ps =>
    match (propose root s p).find? (Linear.check xs) with
    | some w => some w
    | none => tryPeriods xs root s ps

theorem valid {xs root : Picture} {s : Nat} {ps : List Nat} {w : Linear.Model}
    (ok : tryPeriods xs root s ps = some w) : Linear.Sound xs w := by
  induction ps with
  | nil => contradiction
  | cons p ps ih =>
    rw [tryPeriods] at ok
    split at ok
    · next a ha =>
      cases ok
      exact Linear.check_sound (List.find?_some ha)
    · exact ih ok

theorem exhausted (xs root : Picture) (s : Nat) (ps : List Nat) :
    tryPeriods xs root s ps = none ↔
      ∀ p ∈ ps, ∀ a ∈ propose root s p, Linear.check xs a ≠ true := by
  induction ps with
  | nil => simp [tryPeriods]
  | cons p ps ih =>
    rw [tryPeriods]
    cases h : (propose root s p).find? (Linear.check xs) with
    | none =>
      have v := List.find?_eq_none.mp h
      simp only [ih,List.mem_cons]
      constructor
      · intro a q hq
        rcases hq with rfl|a'
        · exact v
        · exact a _ a'
      · exact fun a q hq => a q (Or.inr hq)
    | some a =>
      constructor
      · intro h; contradiction
      · intro no
        exact False.elim (no p (List.mem_cons_self ..) a (List.mem_of_find?_eq_some h)
          (List.find?_some h))

def search (xs : Picture) (s : Nat) : Option Linear.Model :=
  let root := Blocks.simulate xs s
  if root.isEmpty || root.length > 4096 then none else tryPeriods xs root s periods

theorem sound {xs : Picture} {s : Nat} {w : Linear.Model} (ok : search xs s = some w) :
    Linear.Sound xs w := by
  unfold search at ok
  dsimp only at ok
  split at ok
  · contradiction
  · exact valid ok

def solve (xs : Picture) (s : Nat) : Option Linear.Model :=
  (search xs s).orElse (fun _ => if s == 0 then none else search xs 0)

theorem solved {xs : Picture} {s : Nat} {w : Linear.Model} (ok : solve xs s = some w) :
    Linear.Sound xs w := by
  unfold solve at ok
  cases h : search xs s with
  | none =>
    simp only [h,Option.orElse] at ok
    split at ok
    · contradiction
    · exact sound ok
  | some a =>
    simp only [h,Option.orElse,Option.some.injEq] at ok
    exact sound (ok ▸ h)

def seek (xs : Picture) (s : Nat) : Option Reader :=
  (solve xs s).map fun w => (Linear.load xs w 255).value

theorem seek_sound {xs : Picture} {s : Nat} {r : Reader} (ok : seek xs s = some r)
    (t : Nat) : run (live xs) t = (r t).1 ∧ Population (run (live xs) t) (r t).2 := by
  obtain ⟨w,h,rfl⟩ := Option.map_eq_some_iff.mp ok
  exact Linear.load_sound (solved h) 255 t

-- Use this after the bounded search for long horizons. For a short
-- horizon give the chart search priority, except at checkpoint zero.
def choose (xs : Picture) (s : Nat) (other : Unit → Option Reader) :=
  if s == 0 || 512 ≤ s then (seek xs s).orElse other
  else (other ()).orElse (fun _ => seek xs s)

theorem choose_sound {xs : Picture} {s : Nat} {r : Reader} {other : Unit → Option Reader}
    (next : ∀ a, other () = some a → ∀ t : Nat, run (live xs) t = (a t).1 ∧
        Population (run (live xs) t) (a t).2)
    (ok : choose xs s other = some r) (t : Nat) :
    run (live xs) t = (r t).1 ∧ Population (run (live xs) t) (r t).2 := by
  unfold choose at ok
  split at ok
  · cases h : seek xs s with
    | none => exact next r (by simpa [h,Option.orElse] using ok) t
    | some a =>
      simp only [h,Option.orElse,Option.some.injEq] at ok
      subst r
      exact seek_sound h t
  · cases h : other () with
    | none => exact seek_sound (by simpa [h,Option.orElse] using ok) t
    | some a =>
      simp only [h,Option.orElse,Option.some.injEq] at ok
      subst r
      exact next a h t

#print axioms SuperCA.Linear.Search.exhausted
#print axioms SuperCA.Linear.Search.solved
#print axioms SuperCA.Linear.Search.choose_sound
end SuperCA.Linear.Search
