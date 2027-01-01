-- A verified chart plus a geometric clock grows quadratically and still
-- lies outside every fixed-order constant-coefficient linear recurrence.
import MixObstacle
set_option autoImplicit false
set_option maxHeartbeats 2200000
namespace SuperCA.Mix
open Region Space Region.Output
open Geometric (Pic)
open Signal (Trend Irregular)

def Model.hybrid (m : Model) : Bool := m.upper.hasChart != m.lower.hasChart

theorem Model.chart_of_hybrid {m : Model} (h : m.hybrid = true) : m.hasChart = true := by
  unfold Model.hybrid at h
  unfold Model.hasChart
  cases a : m.upper.hasChart <;> cases b : m.lower.hasChart <;> simp_all

namespace Piece
variable {f : Fence} {xs : Pic} {p : Piece}

theorem regular (ok : p.check f xs = true) (pos : p.hasChart = true) : Trend (live xs) := by
  cases p with
  | chart => exact Signal.chart ok
  | clock => contradiction

theorem returns (ok : p.check f xs = true) (neg : p.hasChart = false) :
    Geometric.Ambiguous (live xs) := by
  cases p with
  | chart => contradiction
  | clock =>
    rw [check,Bool.and_eq_true] at ok
    exact (Geometric.peaks (Geometric.check_sound ok.1)).ambiguous
end Piece

theorem irregular {m : Model} {xs : Pic} (ok : Sound xs m) (h : m.hybrid = true) :
    Irregular (live xs) := by
  have a := ok.accepted
  rw [Model.check,Bool.and_eq_true] at a
  have hi (t : Nat) := Output.count (Piece.drawn a.1 t)
  have lo (t : Nat) := Output.count (Piece.drawn a.2 t)
  unfold Model.hybrid at h
  cases e : m.upper.hasChart with
  | true =>
    have low : m.lower.hasChart = false := by cases hl : m.lower.hasChart <;> simp_all
    exact Signal.mix (Piece.regular a.1 e) (Piece.returns a.2 low) hi lo
      (fun t => Model.add ok.accepted (hi t) (lo t))
  | false =>
    have low : m.lower.hasChart = true := by cases hl : m.lower.hasChart <;> simp_all
    exact Signal.mix (Piece.regular a.2 low) (Piece.returns a.1 e) lo hi
      (fun t => by simpa only [Nat.add_comm] using Model.add ok.accepted (hi t) (lo t))

theorem outside {s : String} {m : Model} {d : Extent}
    (dims : d.matches s = true) (ok : Sound (cells s) m) (h : m.hybrid = true) :
    Growth.Quadratic (live (cells s)) ∧ ∀ w, SuperCA.check (cells s) w ≠ true :=
  ⟨quadratic dims ok (Model.chart_of_hybrid h),(irregular ok h).reject⟩

#print axioms SuperCA.Mix.irregular
#print axioms SuperCA.Mix.outside
end SuperCA.Mix
