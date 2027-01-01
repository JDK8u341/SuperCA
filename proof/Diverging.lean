import MosaicInput
set_option autoImplicit false
set_option maxHeartbeats 1800000
namespace Diverging
open Space Region

def source := include_str "../examples/diverging.txt"
def seed := cells source
def raw := include_str "../certificates/diverging.scm"
def model := Mosaic.program raw
def wall : Mosaic.Wall := ⟨⟨1,-2⟩,-480,15,-15⟩

def begins (w : Mosaic.Pack) : Bool :=
  match w.body with
  | .last _ => false
  | .join _ d _ =>
    d.h == wall.h && d.level == wall.level && d.hi == wall.hi && d.lo == wall.lo

theorem split : ∃ a cs, model.body = .join a wall cs := by
  have e : begins model = true := by native_decide
  cases he : model.body with
  | last => simp [begins,he] at e
  | join a d cs =>
    simp only [begins,he,Bool.and_eq_true,beq_iff_eq] at e
    have eq : d = wall := by
      cases d
      simp only [wall] at e ⊢
      obtain ⟨⟨⟨rfl,rfl⟩,rfl⟩,rfl⟩ := e
      rfl
    exact ⟨a,cs,by rw [eq]⟩

theorem parse_ok : Mosaic.accepts source raw = true := by native_decide
theorem ok : Mosaic.verify seed model = true := Mosaic.accepted parse_ok
theorem shape : model.start = 904 ∧ model.period = 60 ∧
    Mosaic.weight model 0 = ⟨11292,570,30⟩ := by native_decide

theorem everyCell (t : Nat) : run (live seed) t = Mosaic.query seed model t :=
  Mosaic.allBoards ok t
theorem exactPop (t : Nat) : Population (run (live seed) t) (Mosaic.count seed model t) :=
  Mosaic.allPopulations ok t
theorem everyCycle (k : Nat) : Population (run (live seed) (904+k*60))
    (11292+570*k+30*choose2 k) := by
  have h := ((Mosaic.allQuadratic ok 0 (by rw [shape.2.1]; decide)).2 k).1
  rw [shape.1,shape.2.1,shape.2.2,Nat.zero_add] at h
  exact h

theorem atMax : Population (run (live seed) (2^64-1))
    1417843195503910305935901696812198396 := by
  have h : Mosaic.count seed model (2^64-1) =
      1417843195503910305935901696812198396 := by native_decide
  rw [← h]
  exact exactPop _

#print axioms everyCell
#print axioms everyCycle
#print axioms atMax
end Diverging
