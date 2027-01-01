-- A proved, executable Life stepper. A single sparse count per site
-- represents the eight neighbor votes and a center vote of weight nine.
import Std.Data.HashMap
import Life
import Lattice
set_option autoImplicit false
set_option maxHeartbeats 1600000
namespace Region
open Space Std

def distinct {α : Type} [BEq α] [Hashable α] (xs : List α) :=
  (HashMap.unitOfList xs).keys

theorem distinctND {α : Type} [BEq α] [LawfulBEq α] [Hashable α] (xs : List α) :
    (distinct xs).Nodup := HashMap.nodup_keys

theorem mem_distinct {α : Type} [BEq α] [LawfulBEq α] [Hashable α] (xs : List α) (a : α) :
    a ∈ distinct xs ↔ a ∈ xs := by
  rw [distinct,HashMap.mem_keys,HashMap.mem_unitOfList,List.contains_iff_mem]

def live (xs : List P) : Board := fun x y => xs.contains ⟨x,y⟩

theorem live_spec (xs : List P) (p : P) : live xs p.x p.y = true ↔ p ∈ xs :=
  List.contains_iff_mem

theorem live_distinct (xs : List P) : live (distinct xs) = live xs := by
  funext x y
  rw [Bool.eq_iff_iff,live_spec _ ⟨x,y⟩,live_spec _ ⟨x,y⟩,mem_distinct]

abbrev Tallies := HashMap P Nat

def bump (m : Tallies) (q : P) (w : Nat) : Tallies :=
  m.alter q fun t => some (t.getD 0 + w)

def scatter (xs : List P) (e : P) (w : Nat) (m : Tallies) :=
  xs.foldl (fun a q => bump a (sub q e) w) m

theorem bump_get (m : Tallies) (q : P) (w : Nat) (p : P) :
    (bump m q w).getD p 0 = m.getD p 0 + (if q = p then w else 0) := by
  simp only [bump,HashMap.getD_alter,beq_iff_eq]
  split
  · next e => subst q; rw [HashMap.getD_eq_getD_getElem?]; rfl
  · simp

theorem scatter_get (xs : List P) (h : xs.Nodup) (e : P) (w : Nat) (m : Tallies) (p : P) :
    (scatter xs e w m).getD p 0 =
      m.getD p 0 + (if add p e ∈ xs then w else 0) := by
  induction xs generalizing m with
  | nil => simp [scatter]
  | cons x xs ih =>
    rw [List.nodup_cons] at h
    change (scatter xs e w (bump m (sub x e) w)).getD p 0 = _
    have eq : sub x e = p ↔ add p e = x := by
      constructor <;> intro he
      · rw [← he]; ext <;> simp [add,sub]
      · rw [← he]; ext <;> simp [add,sub]
    rw [ih h.2,bump_get]
    by_cases ex : add p e = x
    · simp [eq,ex,h.1]
    · simp [eq,ex]

theorem scatter_vote (xs : List P) (h : xs.Nodup) (e : P) (w : Nat) (m : Tallies) (p : P) :
    (scatter xs e w m).getD p 0 =
      m.getD p 0 + (live xs (p.x+e.x) (p.y+e.y)).toNat * w := by
  rw [scatter_get _ h]
  change _ = _ + (live xs (add p e).x (add p e).y).toNat * w
  simp only [← live_spec]
  cases live xs (add p e).x (add p e).y <;> simp

def tally (xs : List P) : Tallies :=
  let m := HashMap.emptyWithCapacity (xs.length*4)
  let m := scatter xs ⟨-1,-1⟩ 1 m
  let m := scatter xs ⟨0,-1⟩ 1 m
  let m := scatter xs ⟨1,-1⟩ 1 m
  let m := scatter xs ⟨-1,0⟩ 1 m
  let m := scatter xs ⟨1,0⟩ 1 m
  let m := scatter xs ⟨-1,1⟩ 1 m
  let m := scatter xs ⟨0,1⟩ 1 m
  let m := scatter xs ⟨1,1⟩ 1 m
  scatter xs ⟨0,0⟩ 9 m

def survives (n : Nat) : Bool := n == 3 || n == 11 || n == 12

theorem rule (c nw n ne w e sw s se : Bool) :
    survives (nw.toNat+n.toNat+ne.toNat+w.toNat+e.toNat+sw.toNat+s.toNat+se.toNat+
      c.toNat*9) = nextBit c nw n ne w e sw s se := by
  have bit (b : Bool) : b.toNat ≤ 1 := by cases b <;> decide
  have h : nw.toNat+n.toNat+ne.toNat+w.toNat+e.toNat+sw.toNat+s.toNat+se.toNat ≤ 8 := by
    have := bit nw
    have := bit n
    have := bit ne
    have := bit w
    have := bit e
    have := bit sw
    have := bit s
    have := bit se
    omega
  rw [Bool.eq_iff_iff]
  cases c <;> simp [survives,nextBit] <;> omega

theorem tally_spec (xs : List P) (h : xs.Nodup) (p : P) :
    survives ((tally xs).getD p 0) = step (live xs) p.x p.y := by
  simp only [tally,scatter_vote _ h,HashMap.getD_emptyWithCapacity,Int.add_zero,
    Nat.mul_one,Nat.zero_add,rule]
  rfl

def sparseStep (xs : List P) : List P :=
  let m := tally xs
  m.keys.filter (fun p => survives (m.getD p 0))

theorem sparseND (xs : List P) : (sparseStep xs).Nodup := HashMap.nodup_keys.filter _

theorem sparseCorrect (xs : List P) (h : xs.Nodup) :
    live (sparseStep xs) = step (live xs) := by
  funext x y
  let p : P := ⟨x,y⟩
  rw [Bool.eq_iff_iff,live_spec _ p,← tally_spec _ h p]
  simp only [sparseStep,List.mem_filter,HashMap.mem_keys]
  refine ⟨And.right,fun hs => ⟨?_,hs⟩⟩
  by_cases hq : p ∈ tally xs
  · exact hq
  · rw [HashMap.getD_eq_fallback hq] at hs
    contradiction

def simulate (xs : List P) : Nat → List P
  | 0 => distinct xs
  | n+1 => sparseStep (simulate xs n)

theorem simND (xs : List P) (n : Nat) : (simulate xs n).Nodup := by
  cases n with
  | zero => exact distinctND xs
  | succ n => exact sparseND _

theorem simCorrect (xs : List P) (n : Nat) : live (simulate xs n) = run (live xs) n := by
  induction n with
  | zero => exact live_distinct xs
  | succ n ih => rw [simulate,sparseCorrect _ (simND _ _),ih,run]

#print axioms Region.simCorrect
end Region
