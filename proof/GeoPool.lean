-- Inspect a light and a regular phase from each 64-generation chunk.
-- Store only the current phase and the lightest one. Any successful return
-- from the heuristic loop carries the recurrence proof from Search.sound.
import GeoSearch
set_option autoImplicit false
set_option maxHeartbeats 1900000
namespace SuperCA.Geometric.Search
open Region Space

structure Answer (xs : Pic) where
  model : Model
  valid : Sound xs model

def attempt (xs root : Pic) (t : Nat) : Option (Answer xs) :=
  match h : probe xs root t with
  | none => none
  | some m => some ⟨m,sound h⟩

def scan (xs : Pic) (horizon : Nat) : Option (Answer xs) := Id.run do
  if let some hit := attempt xs xs 0 then return some hit
  let mut row := Blocks.init xs
  let mut best : Pic := []
  let mut base := 0
  for i in [:horizon] do
    row := Blocks.next row
    if row.isEmpty || row.length > 8192 then return none
    let root := Blocks.extract row (i+1)
    if best.isEmpty || root.length < best.length then
      best := root
      base := i+1
    if (i+1)%64 == 0 || i+1 == horizon then
      if base < i+1 then
        if let some hit := attempt xs best base then return some hit
      if let some hit := attempt xs root (i+1) then return some hit
      best := []
  return none

def solve (xs : Pic) (horizon : Nat) : Option Model :=
  (scan xs horizon).map Answer.model

theorem solved {xs : Pic} {horizon : Nat} {m : Model}
    (ok : solve xs horizon = some m) : Sound xs m := by
  obtain ⟨a,_,rfl⟩ := Option.map_eq_some_iff.mp ok
  exact a.valid

abbrev Reader := Nat → Index.Frame

def seek (xs : Pic) (s : Nat) : Option Reader :=
  (solve xs s).map fun m => (load xs m 255).value

theorem seek_sound {xs : Pic} {s : Nat} {r : Reader} (ok : seek xs s = some r)
    (t : Nat) : run (live xs) t = (r t).1 ∧ Population (run (live xs) t) (r t).2 := by
  obtain ⟨_,h,rfl⟩ := Option.map_eq_some_iff.mp ok
  exact load_sound (solved h) 255 t

def choose (xs : Pic) (s : Nat) (other : Unit → Option Reader) :=
  if s ≥ 512 then (seek xs s).orElse other
  else (other ()).orElse fun _ => seek xs s

theorem choose_sound {xs : Pic} {s : Nat} {r : Reader} {other : Unit → Option Reader}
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

#print axioms SuperCA.Geometric.Search.solved
#print axioms SuperCA.Geometric.Search.choose_sound
end SuperCA.Geometric.Search
