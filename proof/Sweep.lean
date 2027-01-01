-- Advance the decomposed board once per phase. This implements the very
-- same Boolean tests as contact/safe, including their rejection behavior.
import Contact
set_option autoImplicit false
set_option maxHeartbeats 1800000
namespace Region.Layer.Sweep
open Space Std

inductive State where
  | body (xs : List P)
  | moving (d : P) (xs : List P) (next : State)

def state (w : Spec) (r : Nat) (b : List P) : List Cut → State
  | [] => .body (simulate b (w.start+r))
  | c::cs => .moving c.delta (simulate (top c b) r) (state w r (rest c b) cs)

def advance : State → State
  | .body xs => .body (sparseStep xs)
  | .moving d xs next => .moving d (sparseStep xs) (advance next)

theorem advance_eq (w : Spec) (r : Nat) (b : List P) (cs : List Cut) :
    advance (state w r b cs) = state w (r+1) b cs := by
  induction cs generalizing b with
  | nil => rfl
  | cons c cs ih => rw [state,advance,ih,state]; rfl

structure Cache where
  view : View
  times : P → List Nat
  apart : P → Bool

def build (s : Path) (v : P) (w : Spec) : State → Cache
  | .body xs =>
    let ks := learn w.c xs
    ⟨.chart (HashMap.unitOfList ks),
      if slope s = 0 then fun _ => [] else fun q => chartTimes s w.c v q ks,
      fun q => clearPath s w.c v q ks⟩
  | .moving d xs next =>
    let tail := build s v w next
    ⟨.layer d (HashMap.unitOfList xs) tail.view,
      fun q => layerTimes s.stride q v d xs ++ tail.times q,
      fun q => xs.all (fun p => !meet q v p d) && tail.apart q⟩

theorem build_eq (s : Path) (v : P) (w : Spec) (r : Nat) (b : List P) (cs : List Cut) :
    build s v w (state w r b cs) =
      ⟨capture w r b cs,events s v w r b cs,trace s v w r b cs⟩ := by
  induction cs generalizing b with
  | nil => rfl
  | cons c cs ih => rw [state,build,ih]; rfl

def patch (s : Path) (v : P) (w : Spec) (u : List P) (z : State) :=
  let t := build s v w z
  (u.all fun p => (near p).all (stable s w v)) &&
    (List.range (s.lead+s.stride) ++
      (HashMap.unitOfList (u.flatMap fun p => (near p).flatMap t.times)).keys).all fun n =>
        let base := relativeTo v n (t.view.draw w.c n)
        u.all fun p => localRule p (live u) base

def separated (s : Path) (v : P) (w : Spec) (u : List P) (z : State) :=
  let t := build s v w z
  u.all fun p => (near p).all t.apart

def sweep (test : List P → State → Bool) (u : List P) (z : State) : Nat → Bool
  | 0 => true
  | n+1 => test u z && sweep test (sparseStep u) (advance z) n

theorem sweep_eq (test : List P → State → Bool) (w : Spec) (r n : Nat)
    (a b : List P) (cs : List Cut) :
    sweep test (simulate a r) (state w r b cs) n =
      (List.range n).all fun j => test (simulate a (r+j)) (state w (r+j) b cs) := by
  induction n generalizing r with
  | zero => rfl
  | succ n ih =>
    rw [sweep,advance_eq,show sparseStep (simulate a r) = simulate a (r+1) from rfl,
      ih,List.range_succ_eq_map,List.all_cons,List.all_map,Nat.add_zero]
    apply congrArg (fun y => test (simulate a r) (state w r b cs) && y)
    apply List.all_congr rfl
    intro j
    simp only [Function.comp_apply,show r+1+j=r+j.succ by omega]

def check (s : Path) (v : P) (w : Spec) (a b : List P) (cs : List Cut) : Bool :=
  s.ok w.c v && connects a (a.map (fun p => add p v)) w.period &&
    sweep (if s.contact then patch s v w else separated s v w)
      (simulate a 0) (state w 0 b cs) w.period

theorem check_eq (s : Path) (v : P) (w : Spec) (a b : List P) (cs : List Cut) :
    check s v w a b cs =
      (if s.contact then contact s v w a b cs else safe s v w a b cs) := by
  cases h : s.contact <;>
    simp only [check,h,Bool.false_eq_true,ite_false,ite_true,contact,safe,sweep_eq,
      Nat.zero_add,patch,separated,build_eq,compatiblePhase,samples]

#print axioms Region.Layer.Sweep.check_eq
end Region.Layer.Sweep
