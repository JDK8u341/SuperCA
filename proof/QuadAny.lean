-- Unconditional totality for finite inputs, and an optional exact
-- time reduction for whole-board cycles. No fixed-width time type.
import QuadTotal
set_option autoImplicit false
set_option maxHeartbeats 1800000
namespace SuperCA.Quad
open Space Region

def encode2 (a b c d : Bool) : Nat :=
  a.toNat + 2*b.toNat + 16*c.toNat + 32*d.toNat

theorem read2 : ∀ a b c d : Bool, bits 4 (encode2 a b c d) 0 0 = a ∧
    bits 4 (encode2 a b c d) 1 0 = b ∧ bits 4 (encode2 a b c d) 0 1 = c ∧
    bits 4 (encode2 a b c d) 1 1 = d := by decide +kernel

def sample (B : Board) : (d : Nat) → Int → Int → Tile d
  | 0, x, y => encode2 (B x y) (B (x+1) y) (B x (y+1)) (B (x+1) (y+1))
  | d+1, x, y => Q.mkAt fun i j =>
    sample B d (x+shift (width 2 d) i) (y+shift (width 2 d) j)

theorem sample_fits (B : Board) (d : Nat) (x y : Int) :
    Fits (width 2 d) (decode 2 d (sample B d x y)) B x y := by
  induction d generalizing x y with
  | zero =>
    intro i j hi hj
    have e := read2 (B x y) (B (x+1) y) (B x (y+1)) (B (x+1) (y+1))
    rw [width] at hi hj
    have a : i=0 ∨ i=1 := by omega
    have c : j=0 ∨ j=1 := by omega
    rcases c with rfl|rfl <;> rcases a with rfl|rfl <;>
      simp [sample,decode]
    · exact e.1.symm
    · exact e.2.1.symm
    · exact e.2.2.1.symm
    · exact e.2.2.2.symm
  | succ d ih =>
    apply fits_join.mpr
    intro i j
    simp only [sample,get_map,get_mkAt]
    apply ih

-- Choose sufficient spatial and temporal reach in one logarithmic-depth
-- call. This unshared specification can require enormous work. The DAG
-- checker verifies shared evaluations without unfolding this tree.
def anyJump (B : Board) (x y : Int) (s t : Nat) : Board :=
  let d := (s+t).log2+1
  let p := nextTile 2 1 d t (sample B d x y)
  let r := offset (width 2 d) false
  plane (width 2 (d+1)) (decode 2 (d+1) p) (x-r) (y-r)

theorem anyJump_correct (B : Board) (x y : Int) (s : Nat)
    (support : ∀ i j, Outside s x y i j → B i j = false) (t : Nat) :
    anyJump B x y s t = run B t := by
  let d := (s+t).log2+1
  have bound : s+t < 2^d := Nat.lt_log2_self
  have h : Exact (width 2 d) (decode 2 d (sample B d x y)) B x y := by
    refine ⟨sample_fits _ _ _ _,?_⟩
    intro i j e
    apply support
    unfold Outside at *
    rw [width_eq] at e
    omega
  have ht : t ≤ width 1 d := by rw [width_eq,Nat.one_mul]; omega
  have even : width 2 d % 2 = 0 := by rw [width_eq]; omega
  exact (next_correct (by decide) ht even h).eq.symm

theorem repeat_run {B : Board} {s p : Nat}
    (loop : run B (s+p) = run B s) (k : Nat) :
    run B (s+k*p) = run B s := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.succ_mul,← Nat.add_assoc,run_add B (s+k*p),ih,← run_add,loop]

theorem skip {B : Board} {s p : Nat} (_hp : 0 < p)
    (loop : run B (s+p) = run B s) (t : Nat) (ht : s ≤ t) :
    run B t = run B (s+(t-s)%p) := by
  have h : t = s+((t-s)/p)*p + (t-s)%p := by
    have e := Nat.mod_add_div (t-s) p
    rw [Nat.mul_comm p] at e
    omega
  conv => lhs; rw [h]
  rw [run_add B (s+_),repeat_run loop,← run_add]

#print axioms SuperCA.Quad.anyJump_correct
#print axioms SuperCA.Quad.skip
end SuperCA.Quad
