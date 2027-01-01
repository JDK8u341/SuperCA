-- A tick can be exported without expanding the packet train. Its
-- representation uses ordinary points and one line per live word cell.
import GeoRoom
import LinearTiles
set_option autoImplicit false
set_option maxHeartbeats 2500000
namespace SuperCA.Geometric
open Space Region Region.Layer Region.Output

def cloud (xs : Pic) (v : P) := sparse (xs.map fun q => add q v)

theorem cloud_ok (xs : Pic) (v : P) : Tally (cloud xs v) (shift v (live xs)) xs.length := by
  constructor
  · rw [cloud,← Output.length,sparse_cells,List.length_map]
  · intro q h
    rw [cloud,sparse_cells,← live_spec,live_map]
    exact h

def craft (h : P) (d : Option Int) (xs : Pic) : List Tile :=
  match d with
  | none => []
  | some z => cloud xs (scale z h)

theorem craft_ok (h : P) (d : Option Int) (xs : Pic) :
    Tally (craft h d xs) (passenger h d (live xs)) (shiftPop d xs.length) := by
  cases d with
  | none => exact ⟨rfl,by intro q h; contradiction⟩
  | some z => exact cloud_ok _ _

def bars (h : P) (g : Int) (ws : Pic) (n : Nat) :=
  Linear.trains ⟨0,0⟩ [⟨scale g h,ws⟩] n

theorem stack_eq (h : P) (g : Int) (ws : Pic) (n : Nat) :
    stack h g (live ws) n empty = Linear.copies [⟨scale g h,ws⟩] n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [stack_add h g _ n 1,stack,stack,show move h g empty = empty by rfl,
      show union empty (live ws) = union (live ws) empty by rw [unitRight,unitLeft],
      stack_extra,ih,Linear.copies,Fleet.picture,Fleet.part]
    rw [show Fleet.picture n [] = empty by rfl,unitRight]
    have coord : scale n (scale g h) = scale (n*g) h := by
      ext <;> simp only [scale] <;> grind
    rw [coord]; rfl

theorem bars_ok (h : P) (g : Int) (ws : Pic) (n : Nat) :
    Tally (bars h g ws n) (stack h g (live ws) n empty) (n*ws.length) := by
  have agg := Linear.trains_tally ⟨0,0⟩ [⟨scale g h,ws⟩] n
  rw [show scale n ⟨0,0⟩ = scale 0 h by ext <;> simp [scale],
    ← stack_eq,show Fleet.mass [⟨scale g h,ws⟩] = ws.length by simp [Fleet.mass]] at agg
  rw [← move_zero h (stack h g (live ws) n empty)]
  exact agg

theorem stack_tally (h : P) (g : Int) (ws ts : Pic) (n : Nat) :
    Tally (cloud ts (scale (n*g) h) ++ bars h g ws n)
      (stack h g (live ws) n (live ts)) (ts.length+n*ws.length) := by
  have z := combine (cloud_ok ts (scale (n*g) h)) (bars_ok h g ws n)
  rw [← unitRight (live ts),stack_extra]
  exact z

structure Layout where
  core : Pic
  tip : Pic
  packets : Nat
  position : Option Int
  deriving Inhabited

namespace Layout

def picture (l : Layout) (a : Engine) (r : Nat) :=
  union (passenger a.axis l.position (atTime a.ship r))
    (union (stack a.axis a.gap (atTime a.word r) l.packets (atTime l.tip r)) (atTime l.core r))

def total (l : Layout) (a : Engine) (r : Nat) :=
  shiftPop l.position (number a.ship r) +
    (number l.tip r + l.packets * number a.word r + number l.core r)

def emit (l : Layout) (a : Engine) (r : Nat) : List Tile :=
  craft a.axis l.position (Blocks.simulate a.ship r) ++
    ((cloud (Blocks.simulate l.tip r) (scale (l.packets*a.gap) a.axis) ++
      bars a.axis a.gap (Blocks.simulate a.word r) l.packets) ++
      sparse (Blocks.simulate l.core r))

theorem tally (l : Layout) (a : Engine) (r : Nat) :
    Tally (l.emit a r) (l.picture a r) (l.total a r) := by
  simp only [picture,atTime,← Blocks.simCorrect]
  exact combine (craft_ok _ _ _) (combine (stack_tally _ _ _ _ _)
    (Output.tally (sparse_ok (Blocks.simND _ _)) ⟨_,Blocks.simND _ _,rfl,live_spec _⟩))

end Layout

structure Tick (a : Engine) (l : Layout) (b c : Board) : Prop where
  wrap : run b a.tick = c
  emit : ∀ r : Nat, r < a.tick → Covers (l.emit a r) (run b r)

namespace Engine

def locate (a : Engine) (c tip : Pic) (k : Nat) (d : Option Int) : Layout :=
  ⟨c,tip,k,carry d (k*a.gap)⟩

theorem tick_ok {a : Engine} {c c' tip : Pic} {k : Nat} {d : Option Int}
    (mobile : a.Mobile) (spawn : a.Spawns c c') (h : a.Safe c tip k d) :
    Tick a (a.locate c tip k d) (a.scene c tip k d 0)
      (union (passenger a.axis (carry d (k*a.gap+a.speed)) (live a.ship))
        (union (a.emerged tip k) (live c'))) := by
  refine ⟨end_tick mobile spawn h,?_⟩
  intro r hr
  rw [evolves h r (Nat.le_of_lt hr)]
  have counted := total (h r hr)
  have out := (a.locate c tip k d).tally a r
  rw [split_scene] at counted ⊢
  apply covers out
  simp only [Layout.total,locate,shiftPop,carry,Option.isSome_map,census,Nat.add_assoc] at counted ⊢
  exact counted

end Engine
#print axioms SuperCA.Geometric.Engine.tick_ok
end SuperCA.Geometric
