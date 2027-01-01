-- The rectangle is a restriction on the input at time zero. The output
-- is defined on Z². A finite propagation bound is proved for every size.
import Input
set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace Region
open Space

structure Extent where
  width : Nat
  height : Nat
  deriving Inhabited, DecidableEq, Repr

def Extent.allowed (d : Extent) : Bool :=
  decide (1 ≤ d.width ∧ d.width ≤ 4096 ∧ 1 ≤ d.height ∧ d.height ≤ 4096)

def Extent.matches (d : Extent) (s : String) : Bool :=
  d.allowed && rectangle s && (tokens s).length == d.height &&
    (tokens s).all fun row => row.length == d.width

def readSize (u : String) : Option Extent := do
  let d ← match (u.replace "X" "x").splitOn "x" with
    | [v] => do
      let n ← v.toNat?
      pure (Extent.mk n n)
    | [x,y] => do pure (Extent.mk (← x.toNat?) (← y.toNat?))
    | _ => none
  guard d.allowed
  return d

def Extent.inside (d : Extent) (t : Nat) (x y : Int) : Prop :=
  -(t:Int) ≤ x ∧ x < d.width+(t:Int) ∧ -(t:Int) ≤ y ∧ y < d.height+(t:Int)

theorem Extent.initial {d : Extent} {s : String} (ok : d.matches s = true)
    (p : P) (on : p ∈ cells s) : d.inside 0 p.x p.y := by
  simp only [Extent.matches,Bool.and_eq_true,List.all_eq_true,beq_iff_eq] at ok
  obtain ⟨⟨_,rows⟩,lengths⟩ := ok
  obtain ⟨⟨row,y⟩,yr,cell⟩ := List.mem_flatMap.mp on
  obtain ⟨⟨ch,x⟩,xc,e⟩ := List.mem_filterMap.mp cell
  have hy := (List.mem_zipIdx yr).2.1
  have hx := (List.mem_zipIdx xc).2.1
  have rowIn : row ∈ tokens s := by
    rw [(List.mem_zipIdx yr).2.2]
    exact List.getElem_mem _
  simp only [String.length_toList,lengths row rowIn] at hx
  simp only [rows] at hy
  dsimp only at e
  split at e
  · cases e
    simp only [Extent.inside,Int.natCast_zero]
    omega
  · contradiction

theorem Extent.dead {d : Extent} {s : String} (ok : d.matches s = true)
    (t : Nat) (x y : Int) (outside : ¬ d.inside t x y) : run (live (cells s)) t x y = false := by
  induction t generalizing x y with
  | zero =>
    rw [run]
    have e := live_spec (cells s) ⟨x,y⟩
    cases h : live (cells s) x y with
    | false => rfl
    | true => exact False.elim (outside (initial ok _ (e.mp h)))
  | succ t ih =>
    rw [run]
    apply stepCongr _ (fun _ _ => false) ⟨x,y⟩ ⟨x,y⟩
    intro i j hi hj
    apply ih
    simp only [Extent.inside] at outside ⊢
    omega

theorem Extent.exactSize {d e : Extent} {s : String} (a : d.matches s = true)
    (b : e.matches s = true) : d = e := by
  simp only [Extent.matches,Extent.allowed,decide_eq_true_eq,Bool.and_eq_true,List.all_eq_true,
    beq_iff_eq] at a b
  have ne : tokens s ≠ [] := by intro e; simp only [e,List.length_nil] at a; omega
  obtain ⟨r,hr⟩ := List.exists_mem_of_ne_nil _ ne
  have ea := a.2 _ hr
  have eb := b.2 _ hr
  cases d; cases e
  simp only [Extent.mk.injEq] at *
  omega

#print axioms Region.Extent.initial
#print axioms Region.Extent.dead
#print axioms Region.Extent.exactSize
end Region
