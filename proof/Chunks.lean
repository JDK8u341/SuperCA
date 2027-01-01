import Input
set_option autoImplicit false
set_option maxHeartbeats 800000
namespace Region
open Std Space

-- Optional split points for large instance proofs. Checkpoints are
-- untrusted lists of coordinates. Both sides are independently replayed.
def pairList (s : String) : List P :=
  (s.splitOn "\n").filterMap fun line => do
    let [x,y] := tokens line | none
    return ⟨← x.toInt?, ← y.toInt?⟩

def sameLive (xs ys : List P) : Bool :=
  let target := HashMap.unitOfList ys
  (xs.length == target.keys.length) && xs.all target.contains

theorem sameLive_sound {xs ys : List P} (nd : xs.Nodup) (h : sameLive xs ys = true) :
    live xs = live ys := by
  simp only [sameLive,Bool.and_eq_true,beq_iff_eq,List.all_eq_true,
    HashMap.contains_iff_mem,HashMap.mem_unitOfList,List.contains_iff_mem] at h
  have sub : xs ⊆ distinct ys := fun {p} hp => (mem_distinct _ p).mpr (h.2 p hp)
  funext x y
  rw [Bool.eq_iff_iff,live_spec _ ⟨x,y⟩,live_spec _ ⟨x,y⟩,
    sameSet nd sub (Nat.le_of_eq h.1.symm),mem_distinct]

def march (xs : List P) : Nat → List P
  | 0 => xs
  | n+1 => march (sparseStep xs) n

theorem march_eq (xs : List P) (s n : Nat) :
    march (simulate xs s) n = simulate xs (s+n) := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih =>
    rw [march,show sparseStep (simulate xs s) = simulate xs (s+1) from rfl,
      ih,show s+1+n=s+(n+1) by omega]

def connects (xs ys : List P) (n : Nat) := sameLive (march (distinct xs) n) ys

theorem connected {xs ys : List P} {n : Nat} (h : connects xs ys n = true) :
    run (live xs) n = live ys := by
  have eq : march (distinct xs) n = simulate xs n := by
    have e := march_eq xs 0 n
    rw [Nat.zero_add,simulate] at e
    exact e
  rw [connects,eq] at h
  rw [← simCorrect]
  exact sameLive_sound (simND _ _) h

theorem run_add (b : Board) (s t : Nat) : run b (s+t) = run (run b s) t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    change step (run b (s+t)) = step (run (run b s) t)
    rw [ih]

theorem join_runs {a b c : Board} {s t : Nat} (ha : run a s = b) (hb : run b t = c) :
    run a (s+t) = c := by rw [run_add,ha,hb]

#print axioms Region.connected
end Region
