-- SCV12 stores only a checkpoint and a period. The partition is
-- reconstructed from two independently simulated snapshots. Any bad
-- greedy choice can lose a solution, never certify an incorrect one.
import Fleet
import BlockPages
set_option autoImplicit false
set_option maxHeartbeats 1800000
namespace SuperCA.Fleet
open Region Region.Layer Space

structure Model where
  start : Nat
  period : Nat
  deriving Inhabited, Repr, DecidableEq

def parse (text : String) : Option Model := do
  let ["SCV12",s,p] := tokens text | none
  return ⟨← s.toNat?,← p.toNat?⟩

def push (v : P) (a : List P) (as : List Part) : List Part :=
  if a.isEmpty then as else ⟨v,a⟩ :: as

theorem pushed (v : P) (a : List P) (as : List Part) :
    picture 0 (push v a as) = union (live a) (picture 0 as) := by
  cases a with
  | nil =>
    funext x y
    rw [push,ite_eq_left (by rfl),union,show live [] x y = false from rfl,Bool.false_or]
  | cons p ps => rw [push,ite_eq_right (by simp),picture,zero]

def divide (last : Board) (xs : List P) : List P → List Part
  | [] => push ⟨0,0⟩ xs []
  | v::vs =>
    let f := fun p : P => last (p.x+v.x) (p.y+v.y)
    push v (xs.filter f) (divide last (xs.filter (fun p => !f p)) vs)

theorem start (last : Board) (xs vs : List P) :
    picture 0 (divide last xs vs) = live xs := by
  induction vs generalizing xs with
  | nil =>
    rw [divide,pushed]
    funext x y
    rw [union,picture,Bool.or_false]
  | cons v vs ih =>
    rw [divide,pushed,ih]
    funext x y
    let p : P := ⟨x,y⟩
    rw [Bool.eq_iff_iff,union,Bool.or_eq_true,live_spec _ p,live_spec _ p,live_spec _ p]
    simp only [List.mem_filter]
    cases last (p.x+v.x) (p.y+v.y) <;> simp

def velocities (p : Nat) : List P :=
  if p%4 != 0 || p > 288 then [] else
    let d : Int := p/4
    [⟨0,0⟩,⟨d,d⟩,⟨d,-d⟩,⟨-d,d⟩,⟨-d,-d⟩,⟨2*d,0⟩,⟨-2*d,0⟩,⟨0,2*d⟩,⟨0,-2*d⟩]

-- A rigid translation can share cells with its previous phase. In that
-- case assigning unchanged cells to the stationary group can fail.
def partition (xs last : List P) (p : Nat) :=
  let d := sub (Components.bounds last).low (Components.bounds xs).low
  if sameLive last (xs.map (fun q => add q d)) then push d xs []
  else divide (Index.compact last).value xs (velocities p)

def propose (xs : List P) (p : Nat) := partition xs (Blocks.simulate xs p) p

theorem propose_eq (xs : List P) (p : Nat) : picture 0 (propose xs p) = live xs := by
  simp only [propose,partition]
  split
  · rw [pushed]
    funext x y
    rw [union,picture,Bool.or_false]
  · exact start _ _ _

def groups (xs : List P) (w : Model) :=
  propose (Blocks.simulate xs w.start) w.period

def check (xs : List P) (w : Model) : Bool :=
  0 < w.period && test w.period (groups xs w)

def frame (xs : List P) (t : Nat) (w : Model) : Index.Frame :=
  if t < w.start then
    let early := Blocks.simulate xs t
    (live early,early.length)
  else
    let k := t-w.start
    let as := phase (k%w.period) (groups xs w)
    (picture (k/w.period) as,mass as)

def board (xs : List P) (t : Nat) (w : Model) := (frame xs t w).1
def population (xs : List P) (t : Nat) (w : Model) := (frame xs t w).2

structure Sound (xs : List P) (w : Model) : Prop where
  accepted : check xs w = true
  full : ∀ t : Nat, run (live xs) t = board xs t w
  size : ∀ t : Nat, Population (run (live xs) t) (population xs t w)

theorem tail (xs : List P) (w : Model) (t : Nat) (ht : w.start ≤ t) :
    run (live xs) t = run (picture 0 (groups xs w)) (t-w.start) := by
  rw [groups,propose_eq,Blocks.simCorrect,← run_add,Nat.add_sub_of_le ht]

theorem exact {xs : List P} {w : Model} (ok : check xs w = true) (t : Nat) :
    run (live xs) t = board xs t w ∧ Population (run (live xs) t) (population xs t w) := by
  unfold board population frame
  by_cases h : t < w.start
  · simp only [ite_eq_left h,← Blocks.simCorrect]
    exact ⟨True.intro,_,Blocks.simND _ _,rfl,live_spec _⟩
  simp only [check,Bool.and_eq_true,decide_eq_true_eq] at ok
  let k := t-w.start
  have v := solution ok.1 ok.2
  have hr := Nat.mod_lt k ok.1
  have e := v.frame _ hr (k/w.period)
  have c := v.count _ hr (k/w.period)
  have eq : k%w.period+k/w.period*w.period = k := by
    rw [Nat.mul_comm,Nat.add_comm,Nat.div_add_mod]
  rw [eq] at e c
  simp only [ite_eq_right h,tail xs w t (by omega)]
  exact ⟨e,c⟩

theorem check_sound {xs : List P} {w : Model} (ok : check xs w = true) : Sound xs w :=
  ⟨ok,fun t => (exact ok t).1, fun t => (exact ok t).2⟩

def verifyFile (s cert : String) :=
  rectangle s && (parse cert).isSome && check (cells s) ((parse cert).getD default)

theorem file_sound {s cert : String} (ok : verifyFile s cert = true) :
    Sound (cells s) ((parse cert).getD default) := by
  rw [verifyFile,Bool.and_eq_true] at ok
  exact check_sound ok.2

theorem periodic {xs : List P} {w : Model} (ok : Sound xs w)
    (t : Nat) (ht : w.start ≤ t) : Population (run (live xs) (t+w.period))
      (population xs t w) := by
  have a := ok.size (t+w.period)
  have e : population xs (t+w.period) w = population xs t w := by
    simp only [population,frame,ite_eq_right (show ¬ t+w.period < w.start by omega),
      ite_eq_right (show ¬ t < w.start by omega),
      show t+w.period-w.start = t-w.start+w.period by omega,Nat.add_mod_right]
  rwa [e] at a

#print axioms SuperCA.Fleet.file_sound
#print axioms SuperCA.Fleet.periodic
end SuperCA.Fleet
