-- Strict sparse input. An occupied point is supplied as two decimal
-- integers on one line. Blank lines and repeated points are harmless.
import MeetingSearch
import LinearSearch
import MixSelect
import MeetingIndex
import Dimensions
set_option autoImplicit false
set_option maxHeartbeats 1400000
namespace SuperCA.Points
open Region Space

def lines (s : String) :=
  ((s.splitOn "\n").map tokens).filter (fun row => !row.isEmpty)

def point (row : List String) : Option P := do
  let [x,y] := row | none
  return ⟨← x.toInt?, ← y.toInt?⟩

def parse (s : String) : Option (List P) := ((lines s).mapM point).map distinct

theorem rows {rs : List (List String)} {xs : List P} (ok : rs.mapM point = some xs)
    (p : P) : p ∈ xs ↔ ∃ r ∈ rs, point r = some p := by
  induction rs generalizing xs with
  | nil => simp at ok; simp [ok]
  | cons r rs ih =>
    cases one : point r with
    | none => simp [List.mapM_cons,one] at ok
    | some q =>
      cases rest : rs.mapM point with
      | none => simp [List.mapM_cons,one,rest] at ok
      | some ys =>
        simp [List.mapM_cons,one,rest] at ok
        subst xs
        simp [ih rest,one,eq_comm]

theorem cells_of {s : String} {xs : List P} (ok : parse s = some xs) (p : P) :
    live xs p.x p.y = true ↔ ∃ r ∈ lines s, point r = some p := by
  obtain ⟨ps,valid,rfl⟩ := Option.map_eq_some_iff.mp ok
  rw [live_spec,mem_distinct,rows valid]

def fits (d : Extent) (xs : List P) : Bool :=
  d.allowed && xs.all fun p => decide (0 ≤ p.x ∧ p.x < d.width ∧ 0 ≤ p.y ∧ p.y < d.height)

theorem dead {xs : List P} {d : Extent} (ok : fits d xs = true)
    (t : Nat) (x y : Int) (outside : ¬ d.inside t x y) : run (live xs) t x y = false := by
  induction t generalizing x y with
  | zero =>
    rw [run]
    cases h : live xs x y with
    | false => rfl
    | true =>
      have hit := (live_spec xs ⟨x,y⟩).mp h
      simp only [fits,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq] at ok
      exact False.elim (outside (by simpa [Extent.inside] using ok.2 _ hit))
  | succ t ih =>
    rw [run]
    apply stepCongr _ (fun _ _ => false) ⟨x,y⟩ ⟨x,y⟩
    intro i j hi hj
    apply ih
    simp only [Extent.inside] at outside ⊢
    omega

-- No width, height, or machine integer is used for this input. Try the
-- isolated encounter pool first and then the regular chart search.
def regions (xs : List P) (horizon : Nat) : Option (Nat → Index.Frame) :=
  match Meeting.Search.solve xs horizon with
  | some w => some (Meeting.load xs w 255).value
  | none =>
    match Discover.solvePoints xs horizon with
    | some w =>
      let d := Index.prepare xs w
      some d.frame
    | none => none

theorem regions_sound {xs : List P} {horizon : Nat} {read : Nat → Index.Frame}
    (ok : regions xs horizon = some read) (t : Nat) :
    run (live xs) t = (read t).1 ∧ Population (run (live xs) t) (read t).2 := by
  unfold regions at ok
  split at ok
  · next w found =>
    cases ok
    exact Meeting.load_sound (Meeting.Search.sound found).accepted 255 t
  · split at ok
    · next w found =>
      cases ok
      exact Index.correct (Discover.points_sound found) t
    · contradiction

def solve (xs : List P) (horizon : Nat) :=
  Mix.Search.choose xs horizon (fun _ =>
    Fleet.choose xs horizon (fun _ => Linear.Search.choose xs horizon (fun _ =>
      Geometric.Search.choose xs horizon (fun _ => regions xs horizon))))

theorem sound {xs : List P} {horizon : Nat} {read : Nat → Index.Frame}
    (ok : solve xs horizon = some read) (t : Nat) :
    run (live xs) t = (read t).1 ∧ Population (run (live xs) t) (read t).2 :=
  Mix.Search.choose_sound (fun _ a =>
    Fleet.choose_sound (fun _ h => Linear.Search.choose_sound (fun _ e =>
      Geometric.Search.choose_sound (fun _ g => regions_sound g) e) h) a) ok t

#print axioms SuperCA.Points.cells_of
#print axioms SuperCA.Points.dead
#print axioms SuperCA.Points.sound
end SuperCA.Points
