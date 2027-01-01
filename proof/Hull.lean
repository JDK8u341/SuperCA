-- Even an exact supporting line (zero safety margin) cannot separate the
-- marked glider from this particular decomposition of the growing region.
import Arms
set_option autoImplicit false
set_option maxHeartbeats 2200000
namespace Inside.Hull
open Space Region Region.Layer

def east (n : Nat) : P := ⟨72+2*(n:Int),36⟩
def south (n : Nat) : P := ⟨39,77+2*(n:Int)⟩
def moving (n : Nat) : P := ⟨56+(n:Int),54+(n:Int)⟩

theorem vertices : east 0 ∈ bodyCells ∧ south 0 ∈ bodyCells ∧ middle ∈ bodyCells ∧
    ((moving 0,⟨1,1⟩) : P × P) ∈ ships := by native_decide

theorem liveVertices (n : Nat) : onCell (coreAt n) (east n) ∧ onCell (coreAt n) (south n) ∧
    onCell (coreAt n) middle ∧ onCell (state n) (moving n) := by
  obtain ⟨a,b,c,d⟩ := vertices
  refine ⟨(same ?_).mpr (anchor a),(same ?_).mpr (anchor b),(same ?_).mpr (anchor c),
    (split n _).mpr (.inr ⟨_,d,?_⟩)⟩
  · rw [show east n = walk (east 0) ⟨1,0⟩ n by ext <;> simp [walk,scale,add,east] <;> omega]
    exact invariant (by decide) (by decide) n
  · rw [show south n = walk (south 0) ⟨0,1⟩ n by ext <;> simp [walk,scale,add,south] <;> omega]
    exact invariant (by decide) (by decide) n
  · exact solid (Nat.zero_le _) (by decide)
  · ext <;> simp [moving,tip,scale,add]

def α (m : Int) := (m+17)*(m+22)+(m+23)*(m+24)
def β (m : Int) := (m+24)*(m+18)+(m+22)*(m+16)
def γ (m : Int) := 4*m+62

theorem positive (n : Nat) : 0 < α n ∧ 0 < β n ∧ 0 < γ n := by
  unfold α β γ
  exact ⟨Int.add_pos (Int.mul_pos (by omega) (by omega)) (Int.mul_pos (by omega) (by omega)),
    Int.add_pos (Int.mul_pos (by omega) (by omega)) (Int.mul_pos (by omega) (by omega)),by omega⟩

theorem barycentric (n : Nat) (h : P) :
    α n * proj h (east n) + β n * proj h (south n) + γ n * proj h middle =
    (α n + β n + γ n) * proj h (moving n) := by
  simp only [α,β,γ,east,south,middle,moving,proj]
  grind

theorem interior (n : Nat) (h : P) :
    ∃ p : P, onCell (coreAt n) p ∧ proj h (moving n) ≤ proj h p := by
  obtain ⟨a,b,c,_⟩ := liveVertices n
  obtain ⟨ha,hb,hc⟩ := positive n
  apply Classical.byContradiction
  intro no
  have low (p : P) (yes : onCell (coreAt n) p) : proj h p < proj h (moving n) :=
    Int.lt_of_not_ge (fun e => no ⟨p,yes,e⟩)
  have ea := Int.mul_lt_mul_of_pos_left (low _ a) ha
  have eb := Int.mul_lt_mul_of_pos_left (low _ b) hb
  have ec := Int.mul_lt_mul_of_pos_left (low _ c) hc
  have eq := barycentric n h
  rw [Int.add_mul,Int.add_mul] at eq
  omega

#print axioms barycentric
#print axioms interior
end Inside.Hull
