import Diverging
import Forced
set_option autoImplicit false
namespace Diverging
open Region Space

theorem cannot : (¬ HasChart (live seed)) ∧ ∀ w : Layer.Pack, Layer.verify seed w ≠ true := by
  obtain ⟨a,cs,e⟩ := split
  exact Mosaic.strict ok e (by decide) (by decide)

theorem rejectedCharts (w : Spec) : Region.verify seed w ≠ true := by
  intro h
  have l := Region.verified h
  exact cannot.1 ⟨w.c,w.period,w.start,dictionary (ph seed w),l.chart,l.positive,all_future l⟩

theorem strictExtension : (¬ HasChart (live seed)) ∧
    (∀ w : Layer.Pack, Layer.verify seed w ≠ true) ∧ SuperCA.Sound seed (.mosaic model) :=
  ⟨cannot.1,cannot.2, SuperCA.check_sound (w := .mosaic model) ok⟩

theorem centered : Corridor.Paired (live seed) ⟨397,678⟩ := by
  apply Corridor.paired
  native_decide

theorem minimal : SuperCA.Sound seed (.mosaic model) ∧
    ∀ w : SuperCA.Program, SuperCA.check seed w = true → Corridor.Many w := by
  obtain ⟨a,cs,e⟩ := split
  exact Corridor.necessary centered ok e (by decide) (by decide)

theorem twoSuffice : ∃ a b, model.body = .join (.last a) wall (.last b) := by
  have pair : (match model.body with
    | .join (.last _) _ (.last _) => true
    | _ => false) = true := by native_decide
  obtain ⟨a,c,e⟩ := split
  rw [e] at pair
  cases a with
  | join => contradiction
  | last a =>
    cases c with
    | join => contradiction
    | last b => exact ⟨a,b,e⟩

#print axioms Diverging.minimal
#print axioms Diverging.twoSuffice
#print axioms Diverging.strictExtension
#print axioms Diverging.rejectedCharts
end Diverging
