import Paths
set_option autoImplicit false
set_option maxHeartbeats 1800000
namespace Region.Layer
open Space

structure Cut where
  normal : P
  level : Int
  delta : P
  path : Option Path
  deriving Inhabited, Repr

def Cut.select (c : Cut) (p : P) : Bool :=
  match c.path with
  | none => decide (c.level ≤ proj c.normal p)
  | some s => decide (s.low.x ≤ p.x ∧ p.x ≤ s.high.x ∧ s.low.y ≤ p.y ∧ p.y ≤ s.high.y)

def top (c : Cut) (xs : List P) := xs.filter c.select
def rest (c : Cut) (xs : List P) := xs.filter (fun p => !c.select p)

theorem cut_eq (c : Cut) (xs : List P) : live xs = union (live (top c xs)) (live (rest c xs)) := by
  funext x y
  let p : P := ⟨x,y⟩
  rw [Bool.eq_iff_iff,union,Bool.or_eq_true,live_spec _ p,live_spec _ p,live_spec _ p]
  simp only [top,rest,List.mem_filter]
  cases c.select p <;> simp

theorem live_map (xs : List P) (v : P) :
    live (xs.map (fun p => add p v)) = shift v (live xs) := by
  funext x y
  let p : P := ⟨x,y⟩
  change live _ p.x p.y = live xs (sub p v).x (sub p v).y
  rw [Bool.eq_iff_iff,live_spec _ p,live_spec _ (sub p v),List.mem_map]
  constructor
  · rintro ⟨q,h,e⟩
    have hq : q = sub p v := by rw [← e]; ext <;> simp [sub,add]
    exact hq ▸ h
  · exact fun h => ⟨_,h,by ext <;> simp [add,sub]⟩

def separateTest (h : P) (a b : List P) : Bool :=
  a.all fun p => b.all fun q => decide (proj h q + 2*one h < proj h p)

def joint (h : P) (target a b : List P) : Nat → Bool
  | 0 => sameLive a target
  | k+1 => if separateTest h a b then joint h target (sparseStep a) (sparseStep b) k else false

theorem joint_sound {h : P} {target a b : List P} (s len : Nat)
    (ok : joint h target (simulate a s) (simulate b s) len = true) :
    (∀ r : Nat, r < len → Separated h (run (live a) (s+r)) (run (live b) (s+r))) ∧
    run (live a) (s+len) = live target := by
  induction len generalizing s with
  | zero =>
    rw [joint] at ok
    exact ⟨by simp, (simCorrect a s).symm.trans (sameLive_sound (simND _ _) ok)⟩
  | succ n ih =>
    rw [joint] at ok
    split at ok
    · next e =>
      obtain ⟨future,last⟩ := ih (s+1) ok
      constructor
      · intro r hr
        cases r with
        | zero =>
          rw [Nat.add_zero,← simCorrect,← simCorrect]
          simp only [separateTest,List.all_eq_true,decide_eq_true_eq] at e
          intro p q hp hq
          exact e p ((live_spec _ p).mp hp) q ((live_spec _ q).mp hq)
        | succ r =>
          rw [show s+r.succ=s+1+r by omega]
          exact future r (by omega)
      · rw [show s+n.succ=s+1+n by omega]
        exact last
    · contradiction

def bounded (w : Spec) (cuts : List Cut) (h : P) (s : Int) : Bool :=
  cone w.c h s && cuts.all (fun c => decide (proj h c.delta ≤ s))

def atPhase (w : Spec) (r n : Nat) (xs : List P) : List Cut → Board
  | [] => query xs w (r+n*w.period)
  | c::cs => union (shift (scale n c.delta) (live (simulate (top c xs) r)))
                     (atPhase w r n (rest c xs) cs)

end Region.Layer
