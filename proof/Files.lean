import Dense
import Dump
set_option autoImplicit false
namespace FileTest
open Space Region SuperCA DenseA

def doc := include_str "dumps/dense.life"
def t := 2^64-1
theorem audited : Dump.audit source scr doc t = true := by native_decide
theorem exact : ∃ d, Dump.read doc = some d ∧ Dump.Valid d (run (live initial) t) :=
  Dump.audit_sound audited

-- Move an entire triangle one cell to the right, or overwrite a line
-- with an existing equally long one. Both attacks keep the total.
def moved := doc.replace "TILE 2 20 24 -2 0 0 -2" "TILE 2 21 24 -2 0 0 -2"
def repeated := doc.replace "TILE 1 32 24 0 -2 0 0" "TILE 1 30 24 0 -2 0 0"

def matchesNumbers (d : String) : Bool := (Dump.read d).any fun f =>
  f.pop == 85070591730234616004194232410763690221 &&
    f.terms.length == 750 && Output.size f.terms == f.pop

theorem moved_rejected : matchesNumbers moved = true ∧
    Dump.audit source scr moved t = false := by native_decide
theorem repeated_rejected : matchesNumbers repeated = true ∧
    Dump.audit source scr repeated t = false := by native_decide
theorem wrongTime : Dump.audit source scr doc (t-1) = false := by native_decide

-- Two valid files with identical census, identical number of tiles, and
-- different orbiting cells. Check both directions of a file swap.
def inward := include_str "../examples/inside-four.txt"
def outward := include_str "../examples/outside-4.txt"
def paths := include_str "../certificates/inside-four.scp"
def lines := include_str "../certificates/outside-4.scl"
def docIn := include_str "dumps/inside-four.life"
def docOut := include_str "dumps/outside-4.life"

def sameHeader : Bool := (Dump.read docIn).any fun a => (Dump.read docOut).any fun b =>
  a.pop == b.pop && a.terms.length == b.terms.length && a.terms.length == 770 &&
    a.pop == 85070591730234616004194232410763690241

theorem swapped : sameHeader = true ∧ Dump.audit inward paths docOut t = false ∧
    Dump.audit outward lines docIn t = false := by native_decide

theorem pair : Dump.audit inward paths docIn t = true ∧
    Dump.audit outward lines docOut t = true := by native_decide

theorem exactInside : ∃ d, Dump.read docIn = some d ∧
    Dump.Valid d (run (live (cells inward)) t) := Dump.audit_sound pair.1

theorem exactOutside : ∃ d, Dump.read docOut = some d ∧
    Dump.Valid d (run (live (cells outward)) t) := Dump.audit_sound pair.2

#print axioms FileTest.exactInside
#print axioms FileTest.exactOutside
#print axioms FileTest.swapped
#print axioms FileTest.exact
#print axioms moved_rejected
#print axioms repeated_rejected
end FileTest
