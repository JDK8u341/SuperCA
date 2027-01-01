import Input
set_option autoImplicit false
open Region Space

namespace Moving
def source := include_str "../examples/rake-breeder.txt"
def scr := include_str "../certificates/rake-breeder.scr"
def initial := cells source
def model := program scr

theorem ok : accepts source scr = true := by native_decide
theorem everyCell (t : Nat) : run (live initial) t = query initial model t :=
  verify_board (accepted ok) t
theorem exactPop (t : Nat) : Population (run (live initial) t) (count initial model t) :=
  verify_population (accepted ok) t

theorem atMax : Population (run (live initial) (2^64-1))
    708921597751955152967950848406099198 := by
  have h : count initial model (2^64-1) = 708921597751955152967950848406099198 := by native_decide
  rw [← h]
  exact exactPop _

#print axioms Moving.everyCell
#print axioms Moving.atMax
end Moving

namespace Factory
def source := include_str "../examples/p90-rake-factory.txt"
def scr := include_str "../certificates/p90-rake-factory.scr"
def initial := cells source
def model := program scr

theorem ok : accepts source scr = true := by native_decide
theorem everyCell (t : Nat) : run (live initial) t = query initial model t :=
  verify_board (accepted ok) t
theorem exactPop (t : Nat) : Population (run (live initial) t) (count initial model t) :=
  verify_population (accepted ok) t

theorem atMax : Population (run (live initial) (2^64-1))
    472614398501303446892423234099506892 := by
  have h : count initial model (2^64-1) = 472614398501303446892423234099506892 := by native_decide
  rw [← h]
  exact exactPop _

#print axioms Factory.everyCell
#print axioms Factory.atMax
end Factory
