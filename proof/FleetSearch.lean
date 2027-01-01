-- Finite proposal pool. A census mismatch is a cheap rejection filter.
-- Equal censuses never suffice for acceptance.
import FleetFile
set_option autoImplicit false
set_option maxHeartbeats 1700000
namespace SuperCA.Fleet
open Region Region.Layer Space

def periods : List Nat := [12,8,4,24,1,2,3,5,6,7,9,10,11,16,20,30,60,120]

def trial (root : List P) (p : Nat) : Bool :=
  if p == 0 then false else
  let last := Blocks.simulate root p
  if last.length != root.length then false else
  let as := if p%4 != 0 || p > 288 then push ⟨0,0⟩ root []
    else divide (Index.compact last).value root (velocities p)
  test p as

theorem trial_sound {root : List P} {p : Nat} (ok : trial root p = true) :
    0 < p ∧ test p (propose root p) = true := by
  simp only [trial] at ok
  split at ok
  · contradiction
  next h =>
    split at ok
    · contradiction
    · exact ⟨Nat.pos_of_ne_zero (by simpa using h),ok⟩

def search (xs : List P) (s : Nat) (pool : List Nat) : Option Model :=
  let root := Blocks.simulate xs s
  (pool.find? (trial root)).map fun p => ⟨s,p⟩

theorem search_sound {xs : List P} {s : Nat} {pool : List Nat} {w : Model}
    (ok : search xs s pool = some w) : Sound xs w := by
  obtain ⟨p,h,rfl⟩ := Option.map_eq_some_iff.mp ok
  have e := trial_sound (List.find?_some h)
  apply check_sound
  simp only [check,groups,Bool.and_eq_true,decide_eq_true_eq]
  exact e

theorem search_none (xs : List P) (s : Nat) (pool : List Nat) :
    search xs s pool = none ↔ ∀ p ∈ pool, trial (Blocks.simulate xs s) p ≠ true := by
  simp only [search,Option.map_eq_none_iff,List.find?_eq_none]

-- Each motion group has a hash table for every phase. The scalar
-- translations are applied to queries, never to the stored tables.
abbrev Slice := Index.Ready (Nat → Index.Frame)

@[noinline] def freeze : List Part → Slice
  | [] => ⟨fun _ => (fun _ _ => false,0)⟩
  | a::as =>
    let v := a.delta
    let cell := (Index.compact a.cells).value
    let m := a.cells.length
    let rest := freeze as
    ⟨fun n =>
      let tail := rest n
      (union (shift (scale n v) cell) tail.1,m+tail.2)⟩

theorem freeze_eq (as : List Part) (n : Nat) :
    freeze as n = (picture n as,mass as) := by
  induction as with
  | nil => rfl
  | cons a as ih =>
    simp only [freeze,ih,Index.compact_correct,picture,mass,part]

def reader (d : BlockPages.Pages) (w : Model) : Index.Ready (Nat → Index.Frame) :=
  let as := propose (BlockPages.restore d w.start) w.period
  let phases := ((List.range w.period).map fun r => freeze (phase r as)).toArray
  ⟨fun t =>
    if t < w.start then Index.entry (BlockPages.restore d t)
    else
      let k := t-w.start
      (Index.get phases (k%w.period)) (k/w.period)⟩

def load (xs : List P) (w : Model) (stride : Nat) :=
  reader (BlockPages.build xs (stride+1) w.start) w

theorem load_eq {xs : List P} {w : Model} (ok : check xs w = true) (stride t : Nat) :
    load xs w stride t = frame xs t w := by
  have hp : 0 < w.period := by
    simp only [check,Bool.and_eq_true,decide_eq_true_eq] at ok
    exact ok.1
  have hs := Nat.zero_lt_succ stride
  simp only [load,reader,frame]
  split
  · next early =>
    rw [BlockPages.restored xs _ _ _ hs (Nat.le_of_lt early),Index.entry,Index.compact_correct]
  · have hr := Nat.mod_lt (t-w.start) hp
    simp only [BlockPages.restored _ _ _ _ hs (Nat.le_refl _),Index.get,
      List.getElem?_toArray,List.getElem?_map,List.getElem?_range hr,
      Option.map_some,Option.getD_some,groups,freeze_eq]

theorem load_sound {xs : List P} {w : Model} (ok : Sound xs w) (stride t : Nat) :
    run (live xs) t = (load xs w stride t).1 ∧
    Population (run (live xs) t) (load xs w stride t).2 := by
  rw [load_eq ok.accepted]
  exact ⟨ok.full t,ok.size t⟩

abbrev Reader := Nat → Index.Frame
def seek (xs : List P) (s : Nat) : Option Reader :=
  (search xs s periods).map fun w => (load xs w 255).value

theorem seek_sound {xs : List P} {s : Nat} {read : Reader} (ok : seek xs s = some read)
    (t : Nat) : run (live xs) t = (read t).1 ∧ Population (run (live xs) t) (read t).2 := by
  obtain ⟨w,h,rfl⟩ := Option.map_eq_some_iff.mp ok
  exact load_sound (search_sound h) 255 t

-- For long prefixes try bounded motion before retaining a chart history.
def choose (xs : List P) (s : Nat) (other : Unit → Option Reader) : Option Reader :=
  if 512 ≤ s then (seek xs s).orElse other
  else (other ()).orElse (fun _ => seek xs s)

theorem choose_sound {xs : List P} {s : Nat} {read : Reader} {other : Unit → Option Reader}
    (next : ∀ r, other () = some r → ∀ t : Nat, run (live xs) t = (r t).1 ∧
        Population (run (live xs) t) (r t).2)
    (ok : choose xs s other = some read) (t : Nat) :
    run (live xs) t = (read t).1 ∧ Population (run (live xs) t) (read t).2 := by
  unfold choose at ok
  split at ok
  · cases h : seek xs s with
    | none => exact next read (by simpa [h,Option.orElse] using ok) t
    | some a =>
      simp only [h,Option.orElse,Option.some.injEq] at ok
      subst read
      exact seek_sound h t
  · cases h : other () with
    | none => exact seek_sound (by simpa [h,Option.orElse] using ok) t
    | some a =>
      simp only [h,Option.orElse,Option.some.injEq] at ok
      subst read
      exact next a h t

#print axioms SuperCA.Fleet.choose_sound
#print axioms SuperCA.Fleet.search_sound
#print axioms SuperCA.Fleet.search_none
#print axioms SuperCA.Fleet.load_sound
end SuperCA.Fleet
