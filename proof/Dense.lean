import Input
set_option autoImplicit false
open Region Space

namespace DenseA
def source := include_str "../spacefiller2-64.txt"
def scr := include_str "../certificates/spacefiller2.scr"
def initial := cells source
def model := program scr

theorem ok : accepts source scr = true := by native_decide
theorem everyCell (t : Nat) : run (live initial) t = query initial model t :=
  verify_board (accepted ok) t
theorem exactPop (t : Nat) : Population (run (live initial) t) (count initial model t) :=
  verify_population (accepted ok) t

theorem atMax : Population (run (live initial) (2^64-1))
    85070591730234616004194232410763690221 := by
  have h : count initial model (2^64-1) = 85070591730234616004194232410763690221 := by native_decide
  rw [← h]
  exact exactPop _

#print axioms DenseA.everyCell
#print axioms DenseA.atMax
end DenseA

namespace DenseB
def source := include_str "../examples/max131.txt"
def scr := include_str "../certificates/max131.scr"
def initial := cells source
def model := program scr

theorem ok : accepts source scr = true := by native_decide
theorem everyCell (t : Nat) : run (live initial) t = query initial model t :=
  verify_board (accepted ok) t
theorem exactPop (t : Nat) : Population (run (live initial) t) (count initial model t) :=
  verify_population (accepted ok) t

theorem atMax : Population (run (live initial) (2^64-1))
    85070591730234615985747488337054138527 := by
  have h : count initial model (2^64-1) = 85070591730234615985747488337054138527 := by native_decide
  rw [← h]
  exact exactPop _

#print axioms DenseB.everyCell
#print axioms DenseB.atMax
end DenseB
