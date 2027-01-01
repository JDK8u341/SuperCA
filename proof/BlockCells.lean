-- Certified conversion back to an ordinary sparse set in the original
-- global coordinates. The output has no multiplicities.
import BlockStart
import Chunks
set_option autoImplicit false
set_option maxHeartbeats 1700000
namespace Region.Blocks
open Space Streams

def index (n : Nat) (p : P) : P := ⟨(p.x-n)/2,(p.y-n)/2⟩

def square (n : Nat) (a : Item) : List P :=
  let x := 2*a.x+n
  let y := 2*a.y+n
  [⟨x,y⟩,⟨x+1,y⟩,⟨x,y+1⟩,⟨x+1,y+1⟩]

def active (n : Nat) (v : Nat) (p : P) :=
  test v ((p.x-n)%2) ((p.y-n)%2)

def points (n : Nat) (a : Item) :=
  (square n a).filter (active n a.value)

def extract (xs : Row) (n : Nat) := xs.flatMap (points n)

theorem mem_points (p : P) (n : Nat) (a : Item) :
    p ∈ points n a ↔ index n p = a.pos ∧ active n a.value p = true := by
  rw [points,List.mem_filter]
  apply and_congr_left'
  simp only [square,List.mem_cons,List.not_mem_nil,or_false,index,Item.pos,P.ext_iff]
  omega

theorem pointsND (n : Nat) (a : Item) : (points n a).Nodup := by
  have nd : (square n a).Nodup := by
    simp only [square,List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,List.nodup_nil,
        not_false_eq_true,and_true,P.ext_iff]
    omega
  exact nd.filter _

theorem unique {xs : Row} (h : Sorted xs) {a b : Item} (ha : a ∈ xs) (hb : b ∈ xs)
    (e : a.pos = b.pos) : a = b := by
  have hv := get_present h ha
  rw [e,get_present h hb] at hv
  cases a
  cases b
  simp only [Item.pos,P.ext_iff] at e
  simp only at hv
  simp only [e.1,e.2,hv]

theorem extractND {xs : Row} (h : Sorted xs) (n : Nat) : (extract xs n).Nodup := by
  have nd : xs.Nodup := List.nodup_iff_pairwise_ne.mpr (List.Pairwise.imp
    (by intro a b ht e; subst b; exact apart ht rfl) h)
  apply flatND _ nd (fun a _ => pointsND n a)
  intro a ha b hb p pa pb
  exact unique h ha hb (((mem_points _ _ _).mp pa).1.symm.trans ((mem_points _ _ _).mp pb).1)

theorem mem_extract {xs : Row} (h : Sorted xs) (n : Nat) (p : P) :
    p ∈ extract xs n ↔ decode xs n p.x p.y = true := by
  simp only [extract,List.mem_flatMap,mem_points]
  change _ ↔ active n (get xs (index n p)) p = true
  constructor
  · rintro ⟨a,ha,eq,hit⟩
    rwa [eq,get_present h ha]
  · intro hit
    by_cases e : ∃ a ∈ xs, index n p = a.pos
    · obtain ⟨a,ha,eq⟩ := e
      rw [eq,get_present h ha] at hit
      exact ⟨a,ha,eq,hit⟩
    · have no : ∀ a ∈ xs, index n p ≠ a.pos := fun a ha eq => e ⟨a,ha,eq⟩
      rw [get_absent no,active,test_zero] at hit
      contradiction

theorem extract_spec {xs : Row} (h : Sorted xs) (n : Nat) :
    live (extract xs n) = decode xs n := by
  funext x y
  rw [Bool.eq_iff_iff,live_spec _ ⟨x,y⟩,mem_extract h]

def simulate (xs : List P) (n : Nat) := extract (walk (init xs) n) n

theorem simND (xs : List P) (n : Nat) : (simulate xs n).Nodup :=
  extractND (walked xs n).1 n

theorem simCorrect (xs : List P) (n : Nat) : live (simulate xs n) = run (live xs) n :=
  (extract_spec (walked xs n).1 _).trans (walked xs n).2

def connects (xs ys : List P) (n : Nat) := sameLive (simulate xs n) ys

theorem connected {xs ys : List P} {n : Nat} (h : connects xs ys n = true) :
    run (live xs) n = live ys := by
  rw [← simCorrect]
  exact sameLive_sound (simND _ _) h

#print axioms Region.Blocks.simCorrect
#print axioms Region.Blocks.connected
end Region.Blocks
