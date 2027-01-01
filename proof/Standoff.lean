-- An arbitrary background can grow, move or interact internally. A finite
-- separation condition at time zero suffices for the *first* discrepancy.
import Overtake
set_option autoImplicit false
set_option maxHeartbeats 1800000
namespace Standoff
open Region Space Region.Layer Overtake

-- Turn an east/southeast encounter into an east/northeast encounter.
def reflect (k : Nat) (a : Board) : Board :=
  fun x y => a (x-37) (105+k-y)

theorem reflect_step (k : Nat) (a : Board) :
    step (reflect k a) = reflect k (step a) := by
  funext x y
  have reorder (c nw n ne w e sw s se : Bool) :
      nextBit c sw s se w e nw n ne = nextBit c nw n ne w e sw s se := by
    simp only [nextBit]
    have r : sw.toNat+s.toNat+se.toNat+w.toNat+e.toNat+nw.toNat+n.toNat+ne.toNat =
        nw.toNat+n.toNat+ne.toNat+w.toNat+e.toNat+sw.toNat+s.toNat+se.toNat := by omega
    rw [r]
  simp only [step,reflect,show x-1-37=x-37-1 by omega,show x+1-37=x-37+1 by omega,
    show 105+(k:Int)-(y-1)=105+k-y+1 by omega,
    show 105+(k:Int)-(y+1)=105+k-y-1 by omega]
  exact reorder _ _ _ _ _ _ _ _ _

def Clear (base : Board) (k : Nat) : Prop :=
  ∀ x y : Int, y < 200+6*k → base x y = false

theorem empty {base : Board} {k : Nat} (h : Clear base k) (t : Nat)
    (x y : Int) (hy : y+t < 200+6*k) : run base t x y = false := by
  induction t generalizing x y with
  | zero => exact h x y (by omega)
  | succ t ih =>
    rw [run]
    apply stepCongr _ (fun _ _ => false) ⟨x,y⟩ ⟨x,y⟩
    intro i j hi hj
    apply ih
    change y+j+t < 200+6*k
    omega

def flying (ok : Bool) (k t : Nat) := reflect k (Overtake.fleet ok k t)
def projected (base : Board) (ok : Bool) (k t : Nat) :=
  union (flying ok k t) (run base t)
def truth (base : Board) (ok : Bool) (k t : Nat) :=
  run (projected base ok k 0) t

theorem upper (ok : Bool) (k t : Nat) (p : P) (hp : flying ok k t p.x p.y = true) :
    p.y ≤ 84+2*k := by
  let q : P := ⟨p.x-37,105+k-p.y⟩
  change union (left k t) (right ok k t) q.x q.y = true at hp
  rw [union,Bool.or_eq_true] at hp
  rcases hp with hit|hit
  · have b := leftBound k t q hit
    simp only [q] at b
    omega
  · have b := rightBound ok k t q hit
    simp only [q] at b
    omega

theorem separate {base : Board} {k : Nat} (h : Clear base k) (ok : Bool)
    (t : Nat) (ht : t ≤ 113+k*4) : Works (flying ok k t) (run base t) := by
  apply Apart.works
  apply patch_side (h := ⟨0,-1⟩)
  intro p q hp hq
  have hi := upper ok k t p hp
  have lo : 200+6*(k:Int) ≤ q.y+t := by
    apply Classical.byContradiction
    intro small
    exact Bool.noConfusion (hq.symm.trans (empty h t _ _ (by omega)))
  simp only [proj,Int.neg_one_mul,Int.zero_mul,Int.zero_add,show one ⟨0,-1⟩ = 1 by decide]
  omega

theorem correctBefore {base : Board} {k : Nat} (h : Clear base k) (ok : Bool) (t : Nat)
    (ht : t < 113+k*4) : truth base ok k t = projected base ok k t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    change step (truth base ok k t) = _
    rw [ih (by omega),projected,(separate h ok t (by omega)).stepEq,flying,reflect_step,
      Overtake.fleet,(pair ok k t (.inr (by omega))).stepEq]
    rfl

theorem firstError {base : Board} {k : Nat} (h : Clear base k) :
    truth base false k (113+k*4) (120+2*k) 49 = true ∧
      projected base false k (113+k*4) (120+2*k) 49 = false := by
  have free := empty h (113+k*4) (120+2*k) 49 (by omega)
  constructor
  · rw [show 113+k*4 = (112+k*4)+1 by omega]
    change step (truth base false k (112+k*4)) _ _ = true
    rw [correctBefore h _ _ (by omega),projected,(separate h _ _ (by omega)).stepEq,
      union,Bool.or_eq_true]
    left
    rw [flying,reflect_step,fleet_later,move_step]
    simp only [reflect,shift,common,show 120+2*(k:Int)-37-2*k=83 by omega,
      show 105+(k:Int)-49-k=56 by omega]
    exact difference.1
  · rw [projected,union,free,flying,fleet_later]
    simp only [reflect,shift,common,show 120+2*(k:Int)-37-2*k=83 by omega,
      show 105+(k:Int)-49-k=56 by omega,Bool.or_false]
    exact difference.2

theorem firstMismatch {base : Board} {k : Nat} (h : Clear base k) (t : Nat)
    (ht : t ≤ 113+k*4) : truth base false k t = projected base false k t ↔ t < 113+k*4 := by
  refine ⟨fun same => ?_,correctBefore h false t⟩
  apply Classical.byContradiction
  intro bad
  have e : t = 113+k*4 := by omega
  subst t
  have gain := (firstError h).1
  rw [same,(firstError h).2] at gain
  contradiction

-- Shifting a payload down supplies the separation hypothesis directly.
def payload (xs : List P) (k : Nat) : Board := shift ⟨0,200+6*k⟩ (live xs)

theorem clearPayload {xs : List P} (hs : ∀ p ∈ xs, 0 ≤ p.y) (k : Nat) :
    Clear (payload xs k) k := by
  intro x y hy
  cases h : payload xs k x y with
  | false => rfl
  | true =>
    have b := hs _ ((live_spec xs ⟨x-0,y-(200+6*k)⟩).mp h)
    dsimp at b
    omega

def factory := cells (include_str "../examples/p90-rake-factory.txt")
theorem north : ∀ p ∈ factory, 0 ≤ p.y := by native_decide

theorem tilted (k : Nat) :
    (∀ t : Nat, t < 113+k*4 → truth (payload factory k) false k t =
      projected (payload factory k) false k t) ∧
    truth (payload factory k) false k (113+k*4) (120+2*k) 49 = true ∧
    projected (payload factory k) false k (113+k*4) (120+2*k) 49 = false :=
  ⟨correctBefore (clearPayload north k) false,firstError (clearPayload north k)⟩

theorem afterHorizon :
    truth (payload factory 500) false 500 2113 1120 49 = true ∧
    projected (payload factory 500) false 500 2113 1120 49 = false := (tilted 500).2

#print axioms Standoff.firstMismatch
#print axioms Standoff.afterHorizon
end Standoff
