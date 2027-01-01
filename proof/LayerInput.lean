import LayerCheck
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Region.Layer
open Space

structure Pack where
  w : Spec
  cuts : List Cut
  deriving Inhabited, Repr

def readCut (s : String) : Option Cut := do
  let [x,y,z,v,u] := tokens s | none
  return ⟨⟨← x.toInt?,← y.toInt?⟩,← z.toInt?,⟨← v.toInt?,← u.toInt?⟩,none⟩

def readPath (touch : Bool) (s : String) : Option Cut := do
  let [x,y,a,b,u,v,h,i,j,l] := tokens s | none
  let lo : P := ⟨← x.toInt?,← y.toInt?⟩
  let hi : P := ⟨← a.toInt?,← b.toInt?⟩
  let step : P := ⟨← i.toInt?,← j.toInt?⟩
  let plan : Path := ⟨lo,hi,← h.toNat?,step,← l.toNat?,touch⟩
  guard (lo.x ≤ hi.x && lo.y ≤ hi.y && 0 < plan.stride && plan.stride ≤ 256 && plan.lead ≤ 2048)
  return ⟨⟨0,0⟩,0,⟨← u.toInt?,← v.toInt?⟩,some plan⟩

def readSCL (s : String) : Option Pack := do
  let first::more := s.splitOn "\n" | none
  let [tag,size] := tokens first | none
  guard (tag == "SCL4" || tag == "SCP9" || tag == "SCJ10")
  let n ← size.toNat?
  guard (n > 0 && n ≤ 32 && n < more.length)
  let cs ← (more.take n).mapM (if tag == "SCL4" then readCut else readPath (tag == "SCJ10"))
  let w ← readSCR (String.intercalate " " (more.drop n))
  return ⟨w,cs⟩

def program (s : String) := (readSCL s).getD default
def Pack.body (z : Pack) : Spec := {z.w with start := 0}
def root (xs : List P) (z : Pack) := simulate xs z.w.start
def verify (xs : List P) (z : Pack) := test z.body (root xs z) z.cuts
def accepts (s scl : String) :=
  rectangle s && (readSCL scl).isSome && verify (cells s) (program scl)

def query (xs : List P) (z : Pack) (t : Nat) : Board :=
  if t < z.w.start then live (simulate xs t) else
    let s := t-z.w.start
    atPhase z.body (s%z.body.period) (s/z.body.period) (root xs z) z.cuts

def weight (xs : List P) (z : Pack) (r : Nat) := coef z.body r (root xs z) z.cuts
def count (xs : List P) (z : Pack) (t : Nat) : Nat :=
  if t < z.w.start then (simulate xs t).length else
    let s := t-z.w.start
    (weight xs z (s%z.body.period)).eval (s/z.body.period)

theorem verified {xs : List P} {z : Pack} (v : verify xs z = true) :
    Result z.body (root xs z) z.cuts := solution rfl v

theorem accepted {s p : String} (h : accepts s p = true) : verify (cells s) (program p) = true := by
  rw [accepts,Bool.and_eq_true] at h
  exact h.2

theorem allBoards {xs : List P} {z : Pack} (v : verify xs z = true) (t : Nat) :
    run (live xs) t = query xs z t := by
  have u := verified v
  unfold query
  split
  · exact (simCorrect _ _).symm
  · let d := t-z.w.start
    have hp := u.hp
    have h := u.board (d%z.body.period) (Nat.mod_lt _ hp) (d/z.body.period)
    have e : d%z.body.period + d/z.body.period*z.body.period = d := by
      rw [Nat.mul_comm,Nat.add_comm,Nat.div_add_mod]
    rw [e,root,simCorrect,← run_add,show z.w.start+d=t by unfold d; omega] at h
    exact h

theorem allPopulations {xs : List P} {z : Pack} (v : verify xs z = true) (t : Nat) :
    Population (run (live xs) t) (count xs z t) := by
  have u := verified v
  unfold count
  split
  · rw [← simCorrect]
    exact ⟨_,simND _ _,rfl,live_spec _⟩
  · let d := t-z.w.start
    have h := u.count (d%z.body.period) (Nat.mod_lt _ u.hp) (d/z.body.period)
    have e : d%z.body.period + d/z.body.period*z.body.period = d := by
      rw [Nat.mul_comm,Nat.add_comm,Nat.div_add_mod]
    rw [e,root,simCorrect,← run_add,show z.w.start+d=t by unfold d; omega] at h
    exact h

theorem allQuadratic {xs : List P} {z : Pack} (v : verify xs z = true) (r : Nat)
    (hr : r < z.body.period) :
    0 < (weight xs z r).second ∧ ∀ n : Nat,
      Population (run (live xs) (z.w.start+(r+n*z.body.period))) ((weight xs z r).eval n) ∧
      (weight xs z r).eval (n+2) + (weight xs z r).eval n =
        2*(weight xs z r).eval (n+1) + (weight xs z r).second := by
  have u := verified v
  refine ⟨u.growth r hr,fun n => ⟨?_,quadratic _ _⟩⟩
  rw [run_add,← simCorrect]
  exact u.count r hr n

#print axioms Region.Layer.allBoards
#print axioms Region.Layer.allPopulations
#print axioms Region.Layer.allQuadratic
end Region.Layer
