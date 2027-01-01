import Family
import BendCounts
set_option autoImplicit false
namespace Region.Bend
open Space

def draw (s : Scheme) (b : Board) (n : Nat) : Board := fun x y =>
  let q := refPoint s n ⟨x,y⟩
  b q.x q.y

instance : Family.Scheme Scheme where
  ok := Scheme.ok
  draw := draw
  total := total
  subsetTest := subsetTest
  counts := @Bend.counts
  subset_sound := @Bend.subset_sound
  propagate := by
    intro m ok p hp f earlier t
    exact induction_all (f := f) ok hp earlier t

abbrev Spec := Family.Spec Scheme

def readSCW (s : String) : Option Spec := do
  let row::more := s.splitOn "\n" | none
  let ["SCW5",x,y,z] := tokens row | none
  let w ← Band.readSCB (String.intercalate "\n" more)
  guard (w.model.grid.u = standard.u && w.model.grid.v = standard.v)
  let curve : Warp := ⟨⟨← x.toInt?,← y.toInt?⟩,← z.toInt?⟩
  return ⟨⟨curve,w.model.plan⟩,w.start,w.weights⟩

def program (s : String) := (readSCW s).getD default

theorem verified {seed : List P} {w : Spec} (v : Family.verify seed w = true) :
    ∀ t : Nat, run (live seed) t = Family.query (live seed) w t ∧
    Population (run (live seed) t) (Family.count seed w t) := by
  intro t
  exact ⟨Family.allBoards (Family.checked v) t,Family.allPopulations (Family.checked v) t⟩

#print axioms Region.Bend.verified
end Region.Bend
