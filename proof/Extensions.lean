import BendInput
import ForkInput
set_option autoImplicit false
namespace Region
open Space

inductive Extension where
  | bent (s : Bend.Scheme)
  | fork (s : Fork.Scheme)
  deriving Inhabited, Repr

namespace Extension
open Family

def ok : Extension → Bool
  | .bent m => m.ok
  | .fork m => m.ok

def draw : Extension → Board → Nat → Board
  | .bent m => Bend.draw m
  | .fork m => Fork.draw m

def total : Extension → List P → Poly
  | .bent m => Bend.total m
  | .fork m => Fork.total m

def subsetTest : Extension → Nat → List P → List P → Bool
  | .bent m => Bend.subsetTest m
  | .fork m => Fork.subsetTest m

instance : Scheme Extension where
  ok := ok
  draw := draw
  total := total
  subsetTest := subsetTest
  counts := by
    intro m h xs nd n
    cases m with
    | bent c => exact Scheme.counts (m := c) h nd n
    | fork c => exact Scheme.counts (m := c) h nd n
  subset_sound := by
    intro m h n xs target nd len e
    cases m with
    | bent c => exact Scheme.subset_sound (m := c) h nd len e
    | fork c => exact Scheme.subset_sound (m := c) h nd len e
  propagate := by
    intro m ok p hp f earlier t
    cases m with
    | bent c => exact Scheme.propagate (m := c) (f := f) ok hp earlier t
    | fork c => exact Scheme.propagate (m := c) (f := f) ok hp earlier t

abbrev Spec := Family.Spec Extension

def fromBend (w : Bend.Spec) : Spec := ⟨.bent w.model,w.start,w.weights⟩
def fromFork (w : Fork.Spec) : Spec := ⟨.fork w.model,w.start,w.weights⟩

theorem verifyBend (xs : List P) (w : Bend.Spec) :
    Family.verify xs (fromBend w) = Family.verify xs w := by
  have h (root current : List P) (ws : List Poly) :
      Family.sweep (.bent w.model : Extension) root current ws =
      Family.sweep w.model root current ws := by
    induction ws generalizing current with
    | nil => rfl
    | cons a ws ih =>
      rw [Family.sweep,Family.sweep,ih]
      rfl
  rw [Family.verify,Family.verify,Family.verifyTail,Family.verifyTail]
  simp only [fromBend,h]
  rfl

theorem verifyFork (xs : List P) (w : Fork.Spec) :
    Family.verify xs (fromFork w) = Family.verify xs w := by
  have h (root current : List P) (ws : List Poly) :
      Family.sweep (.fork w.model : Extension) root current ws =
      Family.sweep w.model root current ws := by
    induction ws generalizing current with
    | nil => rfl
    | cons a ws ih =>
      rw [Family.sweep,Family.sweep,ih]
      rfl
  rw [Family.verify,Family.verify,Family.verifyTail,Family.verifyTail]
  simp only [fromFork,h]
  rfl
end Extension
end Region
