-- Moving between tiled and packed representations, including the off-by-one
-- choice on odd widths. Padding bits in an untrusted tile are masked away.
import QuadBits
set_option autoImplicit false
set_option maxHeartbeats 1800000
namespace SuperCA.Quad
open Space

def rect (p w : Nat) : Nat → Nat
  | 0 => 0
  | h+1 => (2^w-1) ||| (rect p w h <<< p)

theorem bit_rect {p w i : Nat} (hw : w ≤ p) (hi : i < p) (h j : Nat) :
    bits p (rect p w h) i j = decide (i < w ∧ j < h) := by
  induction h generalizing j with
  | zero => simp [bits,rect]
  | succ h ih =>
    cases j with
    | zero => simp [bits,rect,show ¬ i ≥ p by omega]
    | succ j =>
      have a : ¬ (j+1)*p+i < w := by rw [Nat.succ_mul]; omega
      have c : (j+1)*p+i ≥ p := by rw [Nat.succ_mul]; omega
      have d : (j+1)*p+i-p=j*p+i := by rw [Nat.succ_mul]; omega
      unfold bits at *
      simp only [rect,Nat.testBit_or,Nat.testBit_two_pow_sub_one,decide_eq_false a,
        Nat.testBit_shiftLeft,decide_eq_true c,d,ih,Bool.true_and,Bool.false_or,
        Nat.succ_lt_succ_iff]

theorem shift_rows {p i : Nat} (hi : i < p) (z n j : Nat) :
    bits p (z <<< (n*p)) i j = if j<n then false else bits p z i (j-n) := by
  unfold bits
  rw [Nat.testBit_shiftLeft]
  split
  · next e =>
    have a := Nat.mul_le_mul_right p e
    rw [Nat.succ_mul] at a
    simp only [decide_eq_false (show ¬ j*p+i ≥ n*p by omega),Bool.false_and]
  · next e =>
    have a := Nat.mul_le_mul_right p (Nat.le_of_not_lt e)
    rw [decide_eq_true (show j*p+i ≥ n*p by omega),Bool.true_and,
        Nat.sub_mul,show j*p+i-n*p = j*p-n*p+i by omega]

def maskedPair (w m a b : Nat) := (a &&& m) ||| ((b &&& m) <<< w)

private theorem pair_right {w i : Nat} (hi : i < w+w) (b j : Nat) :
    bits (w+w) ((b &&& rect (w+w) w w) <<< w) i j =
    if i<w then false else bits (w+w) (b &&& rect (w+w) w w) (i-w) j := by
  simp only [bits,Nat.testBit_shiftLeft]
  split
  · next e =>
    cases j with
    | zero => simp [show ¬ i ≥ w by omega]
    | succ j =>
      have a : (j+1)*(w+w)+i-w = j*(w+w)+(w+i) := by rw [Nat.succ_mul]; omega
      have m := bit_rect (w:=w) (p:=w+w) (i:=w+i) (by omega) (by omega) w j
      unfold bits at m
      rw [a,Nat.testBit_and,m]
      simp [show ¬ w+i<w by omega]
  · next e =>
    rw [decide_eq_true (show j*(w+w)+i ≥ w by omega),Bool.true_and,
      show j*(w+w)+i-w=j*(w+w)+(i-w) by omega]

theorem bit_pair {w i : Nat} (hi : i < w+w) (a b j : Nat) :
    bits (w+w) (maskedPair w (rect (w+w) w w) a b) i j =
      if j<w then if i<w then bits (w+w) a i j else bits (w+w) b (i-w) j else false := by
  have r := pair_right hi b j
  have m := bit_rect (w:=w) (by omega : w ≤ w+w) hi w j
  have n := bit_rect (w:=w) (p:=w+w) (i:=i-w) (by omega) (by omega) w j
  unfold bits at *
  simp only [maskedPair,Nat.testBit_or,r,Nat.testBit_and,m,n]
  by_cases h : i<w <;> by_cases e : j<w <;> simp [h,e,show i-w<w by omega]

def glue (w m : Nat) (q : Q Nat) :=
  maskedPair w m q.nw q.ne ||| (maskedPair w m q.sw q.se <<< (w*(w+w)))

theorem bit_glue {w i j : Nat} (hi : i < w+w) (hj : j < w+w) (q : Q Nat) :
    bits (w+w) (glue w (rect (w+w) w w) q) i j =
      join w (q.map (bits (w+w))) i j := by
  have r := shift_rows hi (maskedPair w (rect (w+w) w w) q.sw q.se) w j
  have a := bit_pair hi q.nw q.ne j
  have b := bit_pair hi q.sw q.se (j-w)
  unfold bits at *
  simp only [glue,Nat.testBit_or,r,a,b,join,get_map]
  simp only [Q.get,decide_eq_true_eq,show j-w<w by omega,↓reduceIte]
  split <;> split <;> simp_all only [Bool.or_false,Bool.false_or] <;>
    split <;> first | omega | (split <;> first | omega | rfl)

def localStep (w m r t : Nat) (q : Q Nat) :=
  (sweeps (w+w) (glue w m q) t >>> (r*(w+w)+r)) &&& m

theorem bit_localStep {w r t i j : Nat} (hi : i < w) (hj : j < w) (q : Q Nat) :
    bits (w+w) (localStep w (rect (w+w) w w) r t q) i j =
      bits (w+w) (sweeps (w+w) (glue w (rect (w+w) w w) q) t) (r+i) (r+j) := by
  have m := bit_rect (w:=w) (p:=w+w) (i:=i) (by omega) (by omega) w j
  unfold bits at *
  rw [localStep,Nat.testBit_and,m,decide_eq_true (And.intro hi hj),Bool.and_true,
    Nat.testBit_shiftRight,Nat.add_mul r j,
    show r*(w+w)+r+(j*(w+w)+i) = r*(w+w)+j*(w+w)+(r+i) by omega]

theorem leaf {w r t : Nat} (lo : t ≤ r) (hi : t+r ≤ w) (q : Q Nat) :
    Law w r t (join w (q.map (bits (w+w))))
      (bits (w+w) (localStep w (rect (w+w) w w) r t q)) := by
  intro b x y h i j a c
  have m : Fits (w+w) (bits (w+w) (glue w (rect (w+w) w w) q)) b x y := by
    intro u v hu hv
    rw [bit_glue hu hv]
    exact h u v hu hv
  rw [bit_localStep a c,Int.add_assoc,Int.add_assoc,← Int.natCast_add,← Int.natCast_add]
  exact sweeps_correct m t _ _ (by omega) (by omega) (by omega) (by omega)

#print axioms SuperCA.Quad.leaf
end SuperCA.Quad
