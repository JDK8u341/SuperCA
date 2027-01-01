import Mosaic
import BlockCells
set_option autoImplicit false
set_option maxHeartbeats 1300000
namespace Region.Mosaic
open Space

structure Pack where
  start : Nat
  period : Nat
  body : Chain
  deriving Inhabited, Repr

def readWall (s : String) : Option Wall := do
  let [x,y,z,u,v] := tokens s | none
  return ⟨⟨← x.toInt?,← y.toInt?⟩,← z.toInt?,← u.toInt?,← v.toInt?⟩

def readParts (p : Nat) (rows : List String) : List Wall → Option Chain
  | [] => return .last (← readSCR (String.intercalate " " rows))
  | d::ds => do
    let w ← readSCR (String.intercalate " " (rows.take (p+1)))
    return .join (.last w) d (← readParts p (rows.drop (p+1)) ds)

-- A preorder list of splits gives the number of leaves on the high
-- side at each node. A node with n leaves occupies n-1 split records.
def readNode (s : String) : Option (Nat × Wall) := do
  let [l,x,y,z,u,v] := tokens s | none
  return (← l.toNat?,⟨⟨← x.toInt?,← y.toInt?⟩,← z.toInt?,← u.toInt?,← v.toInt?⟩)

def readTree (p : Nat) : Nat → Nat → List (Nat × Wall) → List String → Option Chain
  | 0,_,_,_ => none
  | _+1,1,[],rows => return .last (← readSCR (String.intercalate " " rows))
  | k+1,n,(l,d)::ds,rows => do
    guard (0 < l && l < n)
    let a ← readTree p k l (ds.take (l-1)) (rows.take (l*(p+1)))
    let b ← readTree p k (n-l) (ds.drop (l-1)) (rows.drop (l*(p+1)))
    return .join a d b
  | _,_,_,_ => none

def readSCM (s : String) : Option Pack := do
  let first::more := s.splitOn "\n" | none
  let [tag,t,p,c] := tokens first | none
  let n ← c.toNat?
  let period ← p.toNat?
  guard (2 ≤ n && n ≤ 12 && n ≤ more.length)
  if tag == "SCT8" then
    let ds ← (more.take (n-1)).mapM readNode
    return ⟨← t.toNat?, period, ← readTree period n n ds (more.drop (n-1))⟩
  guard (tag == "SCM7")
  let ds ← (more.take (n-1)).mapM readWall
  return ⟨← t.toNat?,period,← readParts period (more.drop (n-1)) ds⟩

def program (s : String) := (readSCM s).getD default
def root (xs : List P) (z : Pack) := Blocks.simulate xs z.start
def verify (xs : List P) (z : Pack) := test z.period [] (root xs z) z.body
def accepts (s scm : String) :=
  rectangle s && (readSCM scm).isSome && verify (cells s) (program scm)

def query (xs : List P) (z : Pack) (t : Nat) : Board :=
  if t < z.start then live (simulate xs t) else
    let s := t-z.start
    atPhase z.period (s%z.period) (s/z.period) (root xs z) z.body

def weight (z : Pack) (r : Nat) := coef r z.body
def count (xs : List P) (z : Pack) (t : Nat) : Nat :=
  if t < z.start then (simulate xs t).length else
    let s := t-z.start
    (weight z (s%z.period)).eval (s/z.period)

theorem verified {xs : List P} {z : Pack} (v : verify xs z = true) :
    Result z.period [] (root xs z) z.body := solution v

theorem accepted {s p : String} (h : accepts s p = true) : verify (cells s) (program p) = true := by
  rw [accepts,Bool.and_eq_true] at h
  exact h.2

theorem allBoards {xs : List P} {z : Pack} (v : verify xs z = true) (t : Nat) :
    run (live xs) t = query xs z t := by
  have u := verified v
  unfold query
  split
  · exact (simCorrect _ _).symm
  · let d := t-z.start
    have hp := u.hp
    have h := u.board (d%z.period) (Nat.mod_lt _ hp) (d/z.period)
    have e : d%z.period + d/z.period*z.period = d := by
      rw [Nat.mul_comm,Nat.add_comm,Nat.div_add_mod]
    rw [e,root,Blocks.simCorrect,← run_add,show z.start+d=t by unfold d; omega] at h
    exact h

theorem allPopulations {xs : List P} {z : Pack} (v : verify xs z = true) (t : Nat) :
    Population (run (live xs) t) (count xs z t) := by
  have u := verified v
  unfold count
  split
  · rw [← simCorrect]
    exact ⟨_,simND _ _,rfl,live_spec _⟩
  · let d := t-z.start
    have h := u.count (d%z.period) (Nat.mod_lt _ u.hp) (d/z.period)
    have e : d%z.period + d/z.period*z.period = d := by
      rw [Nat.mul_comm,Nat.add_comm,Nat.div_add_mod]
    rw [e,root,Blocks.simCorrect,← run_add,show z.start+d=t by unfold d; omega] at h
    exact h

theorem allQuadratic {xs : List P} {z : Pack} (v : verify xs z = true) (r : Nat)
    (hr : r < z.period) :
    0 < (weight z r).second ∧ ∀ n : Nat,
      Population (run (live xs) (z.start+(r+n*z.period))) ((weight z r).eval n) ∧
      (weight z r).eval (n+2) + (weight z r).eval n =
        2*(weight z r).eval (n+1) + (weight z r).second := by
  have u := verified v
  refine ⟨u.growth r hr,fun n => ⟨?_,quadratic _ _⟩⟩
  rw [run_add,← Blocks.simCorrect]
  exact u.count r hr n

#print axioms Region.Mosaic.allBoards
#print axioms Region.Mosaic.allPopulations
#print axioms Region.Mosaic.allQuadratic
end Region.Mosaic
