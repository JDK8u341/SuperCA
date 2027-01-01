-- A packed B3/S23 step on arbitrary-length natural numbers. Bits outside
-- the usable interior may wrap across rows. The contract never reads them.
import QuadPlane
set_option autoImplicit false
set_option maxHeartbeats 2500000
namespace SuperCA.Quad
open Space

private def count2 (a b c : Bool) : Bool := (a && b) || ((a ^^ b) && c)

private def selectBit (c a b d e f g : Bool) : Bool :=
  let one := (a ^^ b) ^^ d
  let carry := count2 a b d
  let high2 := (e ^^ f) ^^ g
  let two := high2 ^^ carry
  let four := count2 e f g ^^ (high2 && carry)
  let three := one && two
  let alive4 := c && four
  (three ^^ (three && four)) || (alive4 ^^ (alive4 && (one || two)))

-- Kernel-reduced Boolean identity, independent of cell layout.
private theorem truth : ∀ a b c d e f g h i : Bool,
    selectBit e (a ^^ b ^^ c) (d ^^ e ^^ f) (g ^^ h ^^ i)
      (count2 a b c) (count2 d e f) (count2 g h i) =
      nextBit e a b c d f g h i := by decide +kernel

private def many (a b c : Nat) := (a &&& b) ||| ((a ^^^ b) &&& c)

private def selectBits (c a b d e f g : Nat) : Nat :=
  let one := (a ^^^ b) ^^^ d
  let carry := many a b d
  let high2 := (e ^^^ f) ^^^ g
  let two := high2 ^^^ carry
  let four := many e f g ^^^ (high2 &&& carry)
  let three := one &&& two
  let alive4 := c &&& four
  (three ^^^ (three &&& four)) ||| (alive4 ^^^ (alive4 &&& (one ||| two)))

private theorem bit_many (a b c n : Nat) :
    (many a b c).testBit n = count2 (a.testBit n) (b.testBit n) (c.testBit n) := by
  simp only [many,count2,Nat.testBit_and,Nat.testBit_or,Nat.testBit_xor]

private theorem bit_select (a b c d e f g n : Nat) :
    (selectBits c a b d e f g).testBit n =
      selectBit (c.testBit n) (a.testBit n) (b.testBit n) (d.testBit n)
        (e.testBit n) (f.testBit n) (g.testBit n) := by
  simp only [selectBits,selectBit,Nat.testBit_and,Nat.testBit_or,Nat.testBit_xor,bit_many]

def sweep (p z : Nat) : Nat :=
  let left := z <<< 1
  let right := z >>> 1
  let lo := left ^^^ z ^^^ right
  let hi := many left z right
  selectBits z (lo <<< p) lo (lo >>> p) (hi <<< p) hi (hi >>> p)

def bits (p z : Nat) : Block := fun i j => z.testBit (j*p+i)

theorem bit_sweep (p z i j : Nat) (hi : 0<i) (hj : 0<j) :
    bits p (sweep p z) i j =
      nextBit (bits p z i j)
        (bits p z (i-1) (j-1)) (bits p z i (j-1)) (bits p z (i+1) (j-1))
        (bits p z (i-1) j) (bits p z (i+1) j)
        (bits p z (i-1) (j+1)) (bits p z i (j+1)) (bits p z (i+1) (j+1)) := by
  have pred : (j-1)*p+p=j*p := by rw [← Nat.succ_mul, show (j-1).succ=j by omega]
  have succ : (j+1)*p=j*p+p := Nat.succ_mul _ _
  have g : j*p+i ≥ p := by omega
  have s : j*p+i-p ≥ 1 := by omega
  have t : j*p+i ≥ 1 := by omega
  have u : p+(j*p+i) ≥ 1 := by omega
  simp only [bits,sweep,bit_select,Nat.testBit_shiftLeft,Nat.testBit_shiftRight,
    bit_many,Nat.testBit_xor,decide_eq_true g,decide_eq_true s,decide_eq_true t,
    decide_eq_true u,Bool.true_and,truth]
  congr 2 <;> omega

def sweeps (p z : Nat) : Nat → Nat
  | 0 => z
  | t+1 => sweep p (sweeps p z t)

theorem sweeps_correct {w p z : Nat} {b : Board} {x y : Int}
    (h : Fits w (bits p z) b x y) (t i j : Nat)
    (li : t ≤ i) (ri : i+t < w) (lj : t ≤ j) (rj : j+t < w) :
    run b t (x+i) (y+j) = bits p (sweeps p z t) i j := by
  induction t generalizing i j with
  | zero => exact h _ _ ri rj
  | succ t ih =>
    rw [run,sweeps,bit_sweep _ _ _ _ (by omega) (by omega)]
    unfold step
    rw [show x+(i:Int)-1=x+((i-1:Nat):Int) by omega,
        show x+(i:Int)+1=x+((i+1:Nat):Int) by omega,
        show y+(j:Int)-1=y+((j-1:Nat):Int) by omega,
        show y+(j:Int)+1=y+((j+1:Nat):Int) by omega]
    congr 1 <;> apply ih <;> omega

#print axioms SuperCA.Quad.sweeps_correct
end SuperCA.Quad
