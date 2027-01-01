import Family
import ForkCounts
set_option autoImplicit false
namespace Region.Fork
open Space

instance : Family.Scheme Scheme where
  ok := Scheme.ok
  draw := draw
  total := total
  subsetTest := subsetTest
  counts := @Fork.counts
  subset_sound := @Fork.subset_sound
  propagate := by
    intro m ok p hp f earlier t
    exact induction_all (f := f) ok hp earlier t

abbrev Spec := Family.Spec Scheme

def readSCF (s : String) : Option Spec := do
  let row::more := s.splitOn "\n" | none
  let ["SCF6",h,y,b] := tokens row | none
  let w ← Band.readSCB (String.intercalate "\n" more)
  let f := w.model.plan
  let .last 0 := f.left | none
  let .gap v g e (.last r) := f.right | none
  guard (v == f.a && e == f.a+2)
  let m : Scheme := ⟨w.model.grid,f.a,f.cut,f.vert,g,r,
    ← h.toInt?,← y.toInt?,← b.toInt?⟩
  return ⟨m,w.start,w.weights⟩

def program (s : String) := (readSCF s).getD default

theorem verified {seed : List P} {w : Spec} (v : Family.verify seed w = true) :
    ∀ t : Nat, run (live seed) t = Family.query (live seed) w t ∧
    Population (run (live seed) t) (Family.count seed w t) := by
  intro t
  exact ⟨Family.allBoards (Family.checked v) t,Family.allPopulations (Family.checked v) t⟩

#print axioms Region.Fork.verified
end Region.Fork
