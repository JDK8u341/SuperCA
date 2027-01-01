-- Obstructions based on symmetry in the actual Life orbit.
import Corridor
import Extensions
set_option autoImplicit false
set_option maxHeartbeats 1800000
namespace Region.Corridor
open Space Layer Std

-- o is twice the center. Half-integral centers are permitted.
def Paired (b : Board) (o : P) := ∀ p : P, onCell b p → onCell b (sub o p)

theorem pair_step {b : Board} {o : P} (h : Paired b o) : Paired (step b) o := by
  have atP (x y : Int) : b x y = b (o.x-x) (o.y-y) := by
    apply Bool.eq_iff_iff.mpr
    refine ⟨h ⟨x,y⟩,?_⟩
    intro hit
    have e := h ⟨o.x-x,o.y-y⟩ hit
    simpa only [onCell,sub,show o.x-(o.x-x)=x by omega,show o.y-(o.y-y)=y by omega] using e
  intro p hit
  have bit (i j : Int) : b (o.x-p.x+i) (o.y-p.y+j) = b (p.x-i) (p.y-j) := by
    rw [atP (o.x-p.x+i) (o.y-p.y+j)]
    congr 1 <;> omega
  have rev (c a b d e f g h i : Bool) : nextBit c a b d e f g h i =
      nextBit c i h g f e d b a := by
    simp only [nextBit]
    have r : a.toNat+b.toNat+d.toNat+e.toNat+f.toNat+g.toNat+h.toNat+i.toNat =
        i.toNat+h.toNat+g.toNat+f.toNat+e.toNat+d.toNat+b.toNat+a.toNat := by omega
    rw [r]
  simp only [onCell,sub,step] at hit ⊢
  have b0 := bit 0 0
  have b1 := bit (-1) (-1)
  have b2 := bit 0 (-1)
  have b3 := bit 1 (-1)
  have b4 := bit (-1) 0
  have b5 := bit 1 0
  have b6 := bit (-1) 1
  have b7 := bit 0 1
  have b8 := bit 1 1
  simp only [Int.add_zero,Int.sub_zero,Int.sub_neg,← Int.sub_eq_add_neg] at b0 b1 b2 b3 b4 b5 b6 b7 b8
  rw [b0,b1,b2,b3,b4,b5,b6,b7,b8,rev]
  exact hit

theorem pair_run {b : Board} {o : P} (h : Paired b o) (t : Nat) : Paired (run b t) o := by
  induction t with
  | zero => exact h
  | succ _ h => exact pair_step h

def symmetric (xs : List P) (o : P) : Bool :=
  let t := HashMap.unitOfList xs
  xs.all fun p => t.contains (sub o p)

theorem paired {xs : List P} {o : P} (h : symmetric xs o = true) : Paired (live xs) o := by
  simp only [symmetric,List.all_eq_true,HashMap.contains_iff_mem,HashMap.mem_unitOfList,
    List.contains_iff_mem] at h
  intro p hit
  exact (live_spec _ _).mpr (h p ((live_spec _ _).mp hit))

def Vacates (b : Board) := ∀ p : P, ∃ T : Nat, ∀ t : Nat, T ≤ t → ¬onCell (run b t) p

theorem vacates {b : Board} {h : P} (g : Opens b h) : Vacates b := by
  intro p
  obtain ⟨T,wide⟩ := g (proj h p).natAbs
  refine ⟨T,?_⟩
  intro t ht hit
  have := wide t ht p hit
  omega

theorem box {α : Type} (f : α → Int) (xs : List α) :
    ∃ B : Int, 0 ≤ B ∧ ∀ z ∈ xs, -B ≤ f z ∧ f z ≤ B := by
  induction xs with
  | nil => exact ⟨0,by simp⟩
  | cons x xs ih =>
    obtain ⟨B,hb,h⟩ := ih
    refine ⟨B+(f x).natAbs,by omega,?_⟩
    intro z hz
    rcases List.mem_cons.mp hz with rfl|e
    · omega
    · have := h z e
      omega

theorem eventually (x a cap : Int) (ha : 0 < a) :
    ∃ k : Nat, ∀ n : Nat, k ≤ n → cap < x + (n:Int)*a := by
  refine ⟨(cap-x+1).toNat,?_⟩
  intro n hn
  have h := Int.mul_le_mul_of_nonneg_left (show 1 ≤ a by omega) (Int.natCast_nonneg n)
  rw [Int.mul_one] at h
  omega

#print axioms Region.Corridor.pair_run
end Region.Corridor
