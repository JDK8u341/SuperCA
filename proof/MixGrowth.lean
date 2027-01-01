-- One quadratic component suffices. Its density gives the lower bound.
-- The upper bound follows from finite propagation on the entire board.
import MixIndex
import BitBounds
set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace SuperCA.Mix
open Region Space Region.Output
open Geometric (Pic)

def Lower (b : Board) : Prop :=
  ∃ T L : Nat, 0 < L ∧ ∀ t : Nat, T ≤ t → ∀ n, Population (run b t) n → t*t ≤ L*n

theorem after {b : Board} {s : Nat} (g : Growth.Quadratic (run b s)) : Lower b := by
  obtain ⟨T,L,_,h,_,a⟩ := g
  refine ⟨T+2*s,4*L,Nat.mul_pos (by decide) h,?_⟩
  intro t ht n count
  obtain ⟨m,hpop,l,_⟩ := a (t-s) (by omega)
  rw [← run_add,Nat.add_sub_of_le (by omega)] at hpop
  have eq := population_unique count hpop
  have e : t ≤ 2*(t-s) := by omega
  apply Nat.le_trans (Nat.mul_le_mul e e)
  rw [show 2*(t-s)*(2*(t-s)) = 4*((t-s)*(t-s)) by grind,Nat.mul_assoc,eq]
  exact Nat.mul_le_mul_left _ l

def Piece.hasChart : Piece → Bool
  | .chart _ => true
  | .clock _ => false

theorem Piece.lower {p : Piece} {xs : Pic} {f : Fence} (ok : p.check f xs = true)
    (chart : p.hasChart = true) : Lower (live xs) := by
  cases p with
  | chart w =>
    have a := Growth.certified (Sheet.solved ok).accepted
    rw [Sheet.root,Blocks.simCorrect] at a
    exact after a
  | clock => contradiction

def Model.hasChart (m : Model) := m.upper.hasChart || m.lower.hasChart

theorem lower {m : Model} {xs : Pic} (ok : Sound xs m) (has : m.hasChart = true) :
    Lower (live xs) := by
  have a := ok.accepted
  rw [Model.check,Bool.and_eq_true] at a
  have hi (t : Nat) := Output.count (Piece.drawn a.1 t)
  have lo (t : Nat) := Output.count (Piece.drawn a.2 t)
  rw [Model.hasChart,Bool.or_eq_true] at has
  rcases has with left | right
  · obtain ⟨T,L,pos,b⟩ := Piece.lower a.1 left
    refine ⟨T,L,pos,fun t ht n pop => ?_⟩
    rw [population_unique pop (Model.add ok.accepted (hi t) (lo t))]
    exact Nat.le_trans (b t ht _ (hi t)) (Nat.mul_le_mul_left _ (Nat.le_add_right _ _))
  · obtain ⟨T,L,pos,b⟩ := Piece.lower a.2 right
    refine ⟨T,L,pos,fun t ht n pop => ?_⟩
    rw [population_unique pop (Model.add ok.accepted (hi t) (lo t))]
    exact Nat.le_trans (b t ht _ (lo t)) (Nat.mul_le_mul_left _ (Nat.le_add_left _ _))

theorem quadratic {m : Model} {s : String} {d : Extent}
    (dims : d.matches s = true) (ok : Sound (cells s) m) (has : m.hasChart = true) :
    Growth.Quadratic (live (cells s)) := by
  obtain ⟨T,L,pos,b⟩ := lower ok has
  refine ⟨T+d.width+d.height,L,9,pos,by decide,fun t ht => ?_⟩
  have pop := ok.size t
  refine ⟨_,pop,b t (by omega) _ pop,?_⟩
  have w : d.width + 2*t ≤ 3*t := by omega
  have h : d.height + 2*t ≤ 3*t := by omega
  apply Nat.le_trans (BitBounds.populationBound dims pop)
  rw [show 9*(t*t) = 3*t*(3*t) by grind]
  exact Nat.mul_le_mul w h

#print axioms SuperCA.Mix.quadratic
end SuperCA.Mix
