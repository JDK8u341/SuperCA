import Discover
set_option autoImplicit false
open SuperCA SuperCA.Discover Space Region
namespace FromScratch

-- All inputs are ordinary rectangles. No certificate or coefficient
-- table is imported, and the same search horizon is used in every case.
def initial := include_str "../spacefiller2-64.txt"
def smaller := include_str "../examples/max131.txt"
def one := include_str "../examples/outside-1.txt"
def four := include_str "../examples/outside-4.txt"
def trap := include_str "../examples/late-block.txt"
def inside := include_str "../examples/inside-one.txt"
def fleet := include_str "../examples/inside-four.txt"
def close := include_str "../examples/close-glider.txt"
def spark := include_str "../examples/spark.txt"
def narrow := include_str "../examples/rectangle.txt"
def shared := include_str "../examples/contact.txt"
def closer := include_str "../examples/contact-tight.txt"
def adjacent := include_str "../examples/contact-bad.txt"
def passing := include_str "../examples/pass-by.txt"
def swap := include_str "../examples/same-count.txt"
def overtake := include_str "../examples/overtake.txt"
def nearMiss := include_str "../examples/overtake-bad.txt"

def found (s : String) (n : Nat) : Bool :=
  match auto s 64 with
  | some w => population (cells s) (2^64-1) w == n
  | none => false

theorem correct {s : String} {n : Nat} (h : found s n = true) :
    (∃ w, auto s 64 = some w ∧ Sound (cells s) w) ∧
    Population (run (live (cells s)) (2^64-1)) n := by
  unfold found at h
  cases e : auto s 64 with
  | none => simp [e] at h
  | some w =>
    have p := auto_sound e
    simp only [e,beq_iff_eq] at h
    exact ⟨⟨w,rfl,p⟩, h ▸ p.size (2^64-1)⟩

theorem first : found initial 85070591730234616004194232410763690221 = true := by native_decide
theorem second : found smaller 85070591730234615985747488337054138527 = true := by native_decide
theorem third : found one 85070591730234616004194232410763690226 = true := by native_decide
theorem fourth : found four 85070591730234616004194232410763690241 = true := by native_decide
theorem fifth : found inside 85070591730234616004194232410763690226 = true := by native_decide
theorem sixth : found fleet 85070591730234616004194232410763690241 = true := by native_decide
theorem seventh : found close 85070591730234616004194232410763690226 = true := by native_decide
theorem eighth : found spark 85070591730234616004194232410763690221 = true := by native_decide
theorem ninth : found narrow 85070591730234616004194232410763690221 = true := by native_decide
theorem tenth : found shared 85070591730234616022640976484473241858 = true := by native_decide
theorem eleventh : found closer 85070591730234616022640976484473241802 = true := by native_decide
theorem learnedPass : found passing 85070591730234616004194232410763690231 = true := by native_decide
theorem foundOvertake : found overtake 85070591730234616004194232410763690238 = true := by native_decide
theorem invalidEncounter : (auto nearMiss 64).isNone = true := by native_decide
theorem hiddenError : (auto swap 64).isNone = true := by native_decide
theorem localFailure : (auto adjacent 64).isNone = true := by native_decide
theorem withheld : (auto trap 64).isNone = true := by native_decide

theorem learnedFour : Population (run (live (cells four)) (2^64-1))
    85070591730234616004194232410763690241 := (correct fourth).2

theorem learnedFleet : Population (run (live (cells fleet)) (2^64-1))
    85070591730234616004194232410763690241 := (correct sixth).2

#print axioms FromScratch.learnedFleet
#print axioms FromScratch.correct
#print axioms FromScratch.learnedFour
end FromScratch
