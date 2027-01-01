-- Two independent programs need no common period. They may reach their
-- respective normal forms at completely different times.
import MixChart
import MixMotion
set_option autoImplicit false
set_option maxHeartbeats 2500000
namespace SuperCA.Mix
open Region Space Region.Output Region.Layer Geometric

inductive Piece where
  | chart (w : Region.Spec)
  | clock (m : Geometric.Model)
  deriving Inhabited

namespace Piece
def check (f : Fence) (xs : Pic) : Piece → Bool
  | .chart w => Sheet.check f xs w
  | .clock m => m.check xs && f.clock xs m

def draw (xs : Pic) (t : Nat) : Piece → List Tile
  | .chart w => Sheet.emit xs t w
  | .clock m => Geometric.emit xs t m

variable {p : Piece} {f : Fence} {xs : Pic}

theorem bounds (ok : p.check f xs = true) (t : Nat) : f.holds (run (live xs) t) := by
  cases p with
  | chart w => exact Sheet.confined ok t
  | clock m =>
    rw [check,Bool.and_eq_true] at ok
    exact Fence.clock_ok (Model.valid ok.1) ok.2 t

theorem drawn (ok : p.check f xs = true) (t : Nat) :
    Covers (p.draw xs t) (run (live xs) t) := by
  cases p with
  | chart w => exact Sheet.emit_ok ok t
  | clock m =>
    rw [check,Bool.and_eq_true] at ok
    exact Geometric.emit_ok (Model.valid ok.1) t
end Piece

structure Model where
  h : P
  level : Int
  upper : Piece
  lower : Piece
  deriving Inhabited

namespace Model
def wall (m : Model) : Mosaic.Wall := ⟨m.h,m.level,0,0⟩
def above (m : Model) : Fence := ⟨m.wall.above.h,m.wall.above.bound⟩
def below (m : Model) : Fence := ⟨m.wall.below.h,m.wall.below.bound⟩
def high (m : Model) (xs : Pic) := top m.wall.cut xs
def low (m : Model) (xs : Pic) := rest m.wall.cut xs
def check (m : Model) (xs : Pic) :=
  m.upper.check m.above (m.high xs) && m.lower.check m.below (m.low xs)

variable {m : Model} {xs : Pic}

theorem apart (ok : m.check xs = true) (t : Nat) :
    Separated m.h (run (live (m.high xs)) t) (run (live (m.low xs)) t) := by
  rw [check,Bool.and_eq_true] at ok
  apply Mosaic.separate (w:=m.wall) (n:=0) (Int.le_refl 0)
  · intro p hp
    simpa only [Fence.inside,above,Int.natCast_zero,Int.zero_mul,Int.add_zero] using
      Piece.bounds ok.1 t p hp
  · intro p hp
    simpa only [Fence.inside,below,Int.natCast_zero,Int.zero_mul,Int.add_zero] using
      Piece.bounds ok.2 t p hp

theorem split_run (ok : m.check xs = true) (t : Nat) :
    run (live xs) t = union (run (live (m.high xs)) t) (run (live (m.low xs)) t) := by
  exact congrArg (fun b => run b t) (cut_eq m.wall.cut xs) |>.trans (union_run (apart ok) t)

theorem add (ok : m.check xs = true) {t a b : Nat}
    (ha : Population (run (live (m.high xs)) t) a)
    (hb : Population (run (live (m.low xs)) t) b) :
    Population (run (live xs) t) (a+b) := by
  rw [split_run ok]
  exact union_count (apart ok t) ha hb
end Model

def emit (xs : Pic) (t : Nat) (m : Model) : List Tile :=
  m.upper.draw (m.high xs) t ++ m.lower.draw (m.low xs) t

theorem emit_ok {xs : Pic} {m : Model} (ok : m.check xs = true) (t : Nat) :
    Covers (emit xs t m) (run (live xs) t) := by
  have parts := ok
  rw [Model.check,Bool.and_eq_true] at parts
  obtain ⟨a,b⟩ := parts
  have u := Piece.drawn (xs:=m.high xs) (p:=m.upper) (f:=m.above) a t
  have v := Piece.drawn (xs:=m.low xs) (p:=m.lower) (f:=m.below) b t
  apply covers _ (Model.add ok (Output.count u) (Output.count v))
  rw [Model.split_run ok]
  exact combine (tally u (Output.count u)) (tally v (Output.count v))

def board (xs : Pic) (t : Nat) (m : Model) := Output.board (emit xs t m)
def population (xs : Pic) (t : Nat) (m : Model) := Output.size (emit xs t m)

structure Sound (xs : Pic) (m : Model) : Prop where
  accepted : m.check xs = true
  full : ∀ t : Nat, run (live xs) t = board xs t m
  size : ∀ t : Nat, Population (run (live xs) t) (population xs t m)

theorem check_sound {xs : Pic} {m : Model} (ok : m.check xs = true) : Sound xs m :=
  ⟨ok,fun t => (Output.drawn (emit_ok ok t)).symm,fun t => Output.count (emit_ok ok t)⟩

#print axioms SuperCA.Mix.Model.apart
#print axioms SuperCA.Mix.Model.split_run
#print axioms SuperCA.Mix.check_sound
end SuperCA.Mix
