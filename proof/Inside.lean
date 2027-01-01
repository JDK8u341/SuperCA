import Unified
import Extrema
import TermCount
set_option autoImplicit false
set_option maxHeartbeats 2200000
namespace Inside
open Space Region Region.Layer SuperCA

def source := include_str "../examples/inside-four.txt"
def seed := cells source
def raw := include_str "../certificates/inside-four.scp"
def model := Layer.program raw
def w := model.body
def cs := model.cuts
def xs := Layer.root seed model
def bodyCells := core xs cs
def ships := fleet xs cs
def grid : Chart := ⟨⟨32,32⟩,⟨2,0⟩,⟨0,2⟩,⟨0,0⟩,5,3⟩
def state (n : Nat) := run (live seed) (56+4*n)
def coreAt (n : Nat) := run (live bodyCells) (4*n)

theorem parsed : Layer.accepts source raw = true := by native_decide
theorem ok : Layer.test w xs cs = true := Layer.accepted parsed
theorem sound : Sound seed (.layers model) := check_sound ok
theorem period : w.period = 4 := by native_decide
theorem start : model.w.start = 56 := by native_decide
private local instance : DecidableEq Chart := fun a b => by
  cases a; cases b
  simp only [Chart.mk.injEq]
  infer_instance
theorem shape : w.c = grid := by native_decide
theorem size64 : (tokens source).length = 64 ∧ (tokens source).all
    (fun s => s.length == 64) = true ∧ seed.length = 207 := by native_decide
theorem positive : Growth.Quadratic (live seed) := Growth.certified sound.accepted
theorem atMax : Population (run (live seed) (2^64-1))
    85070591730234616004194232410763690241 := by
  have e : population seed (2^64-1) (.layers model) =
    85070591730234616004194232410763690241 := by native_decide
  rw [← e]
  exact sound.size _

theorem split (n : Nat) (q : P) : onCell (state n) q ↔
    onCell (coreAt n) q ∨ ∃ a ∈ ships, q = tip a n := by
  have u := solution (w := w) rfl ok
  have e := u.board 0 u.hp n
  rw [Nat.zero_add] at e
  have a := splitCycle ok n q
  rw [← e,period,Nat.mul_comm] at a
  have rootEq : live xs = run (live seed) 56 := by rw [xs,Layer.root,simCorrect,start]
  rw [rootEq,← run_add] at a
  exact a

def signature (n : Nat) (q : P) := key grid n q

theorem matchKey (n : Nat) (q : P) : coreAt n q.x q.y =
    dictionary (ph bodyCells w) 0 (signature n q) := by
  have e := bodyForm (seed := bodyCells) (w := w) (core_ok ok) rfl
    (by rw [period]; decide : 0 < w.period) n q
  rw [Nat.zero_add,period,Nat.mul_comm,shape,
    show sub q (scale n grid.drift) = q by ext <;> simp [sub,scale,grid]] at e
  exact e

theorem same {m n : Nat} {p q : P} (e : signature m p = signature n q) :
    onCell (coreAt m) p ↔ onCell (coreAt n) q := by
  simp only [onCell,matchKey,e]

theorem anchor {q : P} (h : q ∈ bodyCells) : onCell (coreAt 0) q := by
  rw [coreAt,Nat.mul_zero,run]
  exact (live_spec _ q).mpr h

theorem everyCell (t : Nat) : run (live seed) t = Layer.query seed model t := sound.full t
#print axioms Inside.everyCell
#print axioms Inside.atMax
end Inside
