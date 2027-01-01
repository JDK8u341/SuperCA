import Life
-- Lean 4.36, only Init. Integer coordinates are relative to cell (32,32).
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 1600000
namespace Space



def fits64 (b : Board) : Prop :=
  ∀ x y, b x y = true → -32 ≤ x ∧ x < 32 ∧ -32 ≤ y ∧ y < 32

def bytes0 : ByteArray :=
  ((include_str "spacefiller2-64.txt").replace "\r" "").toUTF8

def readByte (a : ByteArray) (i : Nat) : Nat :=
  if h : i < a.size then (a.get i h).toNat else 0

def seed : Board := fun x y =>
  if -32 ≤ x ∧ x < 32 ∧ -32 ≤ y ∧ y < 32 then
    readByte bytes0 ((y+32).toNat*65 + (x+32).toNat) == 79
  else false

theorem seedFits : fits64 seed := by
  intro x y h
  unfold seed at h
  split at h
  · assumption
  · contradiction

def early : ByteArray := (include_str "early.dat").toUTF8
def rim : ByteArray := (include_str "rim.dat").toUTF8

def bit (a : ByteArray) (i : Nat) : Bool :=
  Nat.testBit (readByte a (i/6) - 33) (i%6)

def clip (x : Int) : Int :=
  if x ≤ -12 then -12 - x%2 else if x ≥ 12 then 12 + x%2 else x

def dist (x y : Int) : Int := (x.natAbs : Int) + (y.natAbs : Int)
def depth (t : Nat) (x y : Int) : Int := dist x y - 2 * ((t/4 : Nat) : Int)

def shape (t : Nat) : Board := fun x y =>
  if t < 64 then
    if -60 ≤ x ∧ x < 60 ∧ -60 ≤ y ∧ y < 60 then
      bit early ((t*120 + (x+60).toNat)*120 + (y+60).toNat)
    else false
  else
    let d := depth t x y
    if d ≤ 0 then x % 2 == 0
    else if 26 < d then false
    else bit rim ((((t%4)*27+(clip x+13).toNat)*27+(clip y+13).toNat)*27+d.toNat)

-- Complete checks on a finite box, including the transition to the inductive regime.
def finiteCheck : Bool :=
  (List.range 125).all fun i => (List.range 125).all fun j =>
    let x := (i:Int)-62
    let y := (j:Int)-62
    (seed x y == shape 0 x y) &&
      (List.range 68).all fun t => step (shape t) x y == shape (t+1) x y

theorem checked : finiteCheck = true := by native_decide

end Space
