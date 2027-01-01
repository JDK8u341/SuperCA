-- One common tick, in the frame of the last emitted packet. The core
-- may change phase. An optional detached ship advances independently.
import GeoStack
import BlockCells
set_option autoImplicit false
set_option maxHeartbeats 2200000
namespace SuperCA.Geometric
open Space Region Region.Layer

abbrev Pic := List P

structure Engine where
  axis : P
  tick : Nat
  gap : Int
  speed : Int
  word : Pic
  ship : Pic
  deriving Inhabited

def carry (a : Option Int) (d : Int) := a.map (· + d)
def passenger (h : P) (d : Option Int) (s : Board) : Board :=
  match d with
  | none => empty
  | some z => move h z s

theorem slide (h : P) (d : Option Int) (v : Int) (s : Board) :
    move h v (passenger h d s) = passenger h (carry d v) s := by
  cases d with
  | none => rfl
  | some z => simp only [carry,Option.map_some,passenger,move_add,Int.add_comm]

theorem riding (h : P) (d : Option Int) (s : Board) :
    step (passenger h d s) = passenger h d (step s) := by
  cases d with
  | none => rfl
  | some z => exact move_step _ _

theorem carry_add (d : Option Int) (u v : Int) :
    carry (carry d u) v = carry d (u+v) := by
  cases d <;> simp [carry,Int.add_assoc]

def shiftPop (d : Option Int) (a : Nat) := if d.isSome then a else 0

theorem passengerPop (h : P) (d : Option Int) {s : Board} {n : Nat}
    (ok : Population s n) : Population (passenger h d s) (shiftPop d n) := by
  cases d with
  | none => exact ⟨[],by simp,rfl,by intro p; simp [passenger,empty]⟩
  | some z => exact shift_count ok _

def atTime (xs : Pic) (r : Nat) := run (live xs) r
def number (xs : Pic) (r : Nat) := (Blocks.simulate xs r).length

theorem counted (xs : Pic) (r : Nat) : Population (atTime xs r) (number xs r) := by
  rw [atTime,← Blocks.simCorrect]
  exact ⟨_,Blocks.simND _ _,rfl,live_spec _⟩

namespace Engine

def train (a : Engine) (k : Nat) (z : Board) :=
  stack a.axis a.gap (live a.word) k z

def cargo (a : Engine) (tip : Pic) (d : Option Int) (r : Nat) :=
  union (passenger a.axis d (atTime a.ship r)) (atTime tip r)

def scene (a : Engine) (c tip : Pic) (k : Nat) (d : Option Int) (r : Nat) :=
  union (stack a.axis a.gap (atTime a.word r) k (a.cargo tip d r)) (atTime c r)

def census (a : Engine) (c tip : Pic) (k : Nat) (d : Option Int) (r : Nat) :=
  shiftPop d (number a.ship r) + number tip r + k*number a.word r + number c r

theorem split_scene (a : Engine) (c tip : Pic) (k : Nat) (d : Option Int) (r : Nat) :
    a.scene c tip k d r =
    union (passenger a.axis (carry d (k*a.gap)) (atTime a.ship r))
      (union (stack a.axis a.gap (atTime a.word r) k (atTime tip r)) (atTime c r)) := by
  rw [scene,cargo,stack_extra,slide,uassoc]

structure Room (a : Engine) (c tip : Pic) (k : Nat) (d : Option Int) (r : Nat) : Prop where
  clear : Clear a.axis a.gap (atTime a.word r) (a.cargo tip d r)
  front : Separated a.axis (atTime a.word r) (atTime c r)
  first : k = 0 → Separated a.axis (a.cargo tip d r) (atTime c r)
  detached : Separated a.axis (passenger a.axis d (atTime a.ship r)) (atTime tip r)

def Safe (a : Engine) (c tip : Pic) (k : Nat) (d : Option Int) :=
  ∀ r : Nat, r < a.tick → a.Room c tip k d r

theorem next {a : Engine} {c tip : Pic} {k : Nat} {d : Option Int} {r : Nat}
    (h : a.Room c tip k d r) : step (a.scene c tip k d r) = a.scene c tip k d (r+1) := by
  rw [scene,step_union (h.clear.base h.front _ h.first),h.clear.stepStack,
      cargo,step_union h.detached,riding]
  rfl

theorem evolves {a : Engine} {c tip : Pic} {k : Nat} {d : Option Int}
    (h : a.Safe c tip k d) (r : Nat) (hr : r ≤ a.tick) :
    run (a.scene c tip k d 0) r = a.scene c tip k d r := by
  induction r with
  | zero => rfl
  | succ r ih => rw [run,ih (by omega),next (h r hr)]

theorem total {a : Engine} {c tip : Pic} {k : Nat} {d : Option Int} {r : Nat}
    (h : a.Room c tip k d r) :
    Population (a.scene c tip k d r) (a.census c tip k d r) :=
  union_count (h.clear.base h.front _ h.first)
    (h.clear.countStack (counted _ _)
      (union_count h.detached (passengerPop _ _ (counted _ _)) (counted _ _)) _) (counted _ _)

structure Mobile (a : Engine) : Prop where
  word : atTime a.word a.tick = move a.axis a.gap (live a.word)
  ship : atTime a.ship a.tick = move a.axis a.speed (live a.ship)

def Spawns (a : Engine) (c c' : Pic) :=
  atTime c a.tick = union (live a.word) (live c')

def emerged (a : Engine) (tip : Pic) (k : Nat) :=
  a.train k (union (atTime tip a.tick) (live a.word))

theorem arrive {a : Engine} (mobile : a.Mobile) (d : Option Int) :
    passenger a.axis d (atTime a.ship a.tick) =
      passenger a.axis (carry d a.speed) (live a.ship) := by
  rw [mobile.ship]
  cases d with
  | none => rfl
  | some d => exact move_add _ _ _ _

theorem end_tick {a : Engine} {c c' tip : Pic} {k : Nat} {d : Option Int}
    (mobile : a.Mobile) (spawn : a.Spawns c c') (h : a.Safe c tip k d) :
    run (a.scene c tip k d 0) a.tick =
      union (passenger a.axis (carry d (k*a.gap+a.speed)) (live a.ship))
        (union (a.emerged tip k) (live c')) := by
  rw [evolves h _ (Nat.le_refl _),split_scene,mobile.word,arrive mobile,carry_add,
      show atTime c a.tick = _ from spawn,← uassoc _ (live a.word) (live c'),roll,emerged,train]

#print axioms SuperCA.Geometric.Engine.end_tick
#print axioms SuperCA.Geometric.Engine.total
end Engine
end SuperCA.Geometric
