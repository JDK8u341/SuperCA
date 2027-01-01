-- Contracts for overlapping squares. All positions are in the infinite
-- plane, including the corners and the cells outside the input.
import Chunks

set_option autoImplicit false
set_option maxHeartbeats 1600000
namespace SuperCA.Quad
open Space Region

structure Q (α : Type) where
  nw : α
  ne : α
  sw : α
  se : α
  deriving Inhabited, Repr, DecidableEq

variable {α β : Type}

@[inline] def Q.mkAt (f : Bool → Bool → α) : Q α :=
  ⟨f false false, f true false, f false true, f true true⟩

@[inline] def Q.get (q : Q α) (i j : Bool) : α :=
  if j then if i then q.se else q.sw else if i then q.ne else q.nw

@[inline] def Q.map (q : Q α) (f : α → β) : Q β :=
  ⟨f q.nw, f q.ne, f q.sw, f q.se⟩

@[inline] def Q.every (q : Q α) (f : α → Bool) : Bool :=
  f q.nw && f q.ne && f q.sw && f q.se

@[simp] theorem get_mkAt (f : Bool → Bool → α) (i j : Bool) :
    (Q.mkAt f).get i j = f i j := by cases i <;> cases j <;> rfl

@[simp] theorem get_map (q : Q α) (f : α → β) (i j : Bool) :
    (q.map f).get i j = f (q.get i j) := by cases i <;> cases j <;> rfl

@[simp] theorem map_map (q : Q α) (f : α → β) {γ : Type} (g : β → γ) :
    (q.map f).map g = q.map (fun a => g (f a)) := rfl

theorem Q.ext {p q : Q α} (h : ∀ i j, p.get i j = q.get i j) : p = q := by
  have a := h false false
  have b := h true false
  have c := h false true
  have d := h true true
  cases p
  cases q
  simp only [get, Bool.false_eq_true, ↓reduceIte] at a b c d
  rw [a,b,c,d]

theorem every_iff {q : Q α} {f : α → Bool} :
    q.every f = true ↔ ∀ i j, f (q.get i j) = true := by
  simp [Q.every, Bool.forall_bool, Q.get, and_assoc, and_left_comm]

abbrev Block := Nat → Nat → Bool

def Fits (w : Nat) (p : Block) (b : Board) (x y : Int) : Prop :=
  ∀ i j : Nat, i < w → j < w → b (x+i) (y+j) = p i j

def shift (n : Nat) (i : Bool) : Nat := if i then n else 0

def join (w : Nat) (q : Q Block) : Block := fun i j =>
  q.get (decide (w ≤ i)) (decide (w ≤ j)) (if i<w then i else i-w) (if j<w then j else j-w)

theorem fits_join {w : Nat} {q : Q Block} {b : Board} {x y : Int} :
    Fits (w+w) (join w q) b x y ↔
    ∀ u v, Fits w (q.get u v) b (x+shift w u) (y+shift w v) := by
  constructor
  · intro h u v i j hi hj
    specialize h (shift w u+i) (shift w v+j) (by cases u <;> simp [shift] <;> omega)
      (by cases v <;> simp [shift] <;> omega)
    cases u <;> cases v <;>
      simpa [shift, join, hi, hj, Nat.not_le.mpr hi, Nat.not_le.mpr hj,
        show ¬ w+i<w by omega, show ¬ w+j<w by omega, Int.add_assoc] using h
  · intro h i j hi hj
    by_cases a : i<w
    · by_cases c : j<w
      · simpa [join,shift,a,c,Nat.not_le.mpr a,Nat.not_le.mpr c] using h false false i j a c
      · have hc : w ≤ j := by omega
        have r := h false true i (j-w) a (by omega)
        simpa [join,shift,a,c,Nat.not_le.mpr a,hc,Int.ofNat_sub hc,Int.add_assoc,show (w:Int)+(i-w)=i by omega,show (w:Int)+(j-w)=j by omega] using r
    · have ha : w ≤ i := by omega
      by_cases c : j<w
      · have r := h true false (i-w) j (by omega) c
        simpa [join,shift,a,c,ha,Nat.not_le.mpr c,Int.ofNat_sub ha,Int.add_assoc,show (w:Int)+(i-w)=i by omega,show (w:Int)+(j-w)=j by omega] using r
      · have hc : w ≤ j := by omega
        have r := h true true (i-w) (j-w) (by omega) (by omega)
        simpa [join,shift,a,c,ha,hc,Int.ofNat_sub ha,Int.ofNat_sub hc,Int.add_assoc,show (w:Int)+(i-w)=i by omega,show (w:Int)+(j-w)=j by omega] using r

-- Every possible surrounding board is quantified, without assumptions
-- about the outside of the square or about future periodicity.
def Law (w r t : Nat) (p q : Block) : Prop :=
  ∀ (b : Board) (x y : Int), Fits (w+w) p b x y →
    Fits w q (run b t) (x+r) (y+r)

def high (a b c : Bool) := (a && b) || (a && c) || (b && c)
def low (a b c : Bool) := (a ^^ b) ^^ c

theorem two_bits (w : Nat) (a b c : Bool) :
    shift (w+w) (high a b c) + shift w (low a b c) = shift w a + shift w b + shift w c := by
  cases a <;> cases b <;> cases c <;> simp [shift,high,low]

def slide (p : Q (Q α)) (i j k l : Bool) : Q α :=
  Q.mkAt fun a b =>
    (p.get (high i k a) (high j l b)).get (low i k a) (low j l b)

theorem slide_map (p : Q (Q α)) (f : α → β) (i j k l : Bool) :
    slide (p.map fun a => a.map f) i j k l = (slide p i j k l).map f := by
  apply Q.ext
  intro a b
  simp [slide]

theorem fits_slide {w : Nat} {p : Q (Q Block)} {b : Board} {x y : Int}
    (h : Fits ((w+w)+(w+w)) (join (w+w) (p.map (join w))) b x y)
    (i j k l : Bool) :
    Fits (w+w) (join w (slide p i j k l)) b
      (x+shift w i+shift w k) (y+shift w j+shift w l) := by
  apply fits_join.mpr
  intro a c
  have r := fits_join.mp h (high i k a) (high j l c)
  rw [get_map] at r
  have t := fits_join.mp r (low i k a) (low j l c)
  simp only [slide,get_mkAt]
  have e := two_bits w i k a
  have f := two_bits w j l c
  rw [show x+(shift (w+w) (high i k a):Int)+shift w (low i k a) =
          x+shift w i+shift w k+shift w a by omega,
      show y+(shift (w+w) (high j l c):Int)+shift w (low j l c) =
          y+shift w j+shift w l+shift w c by omega] at t
  exact t

theorem compose {w r s a c : Nat} {p : Q (Q Block)} {q : Q Block}
    (mid : Bool → Bool → Q Block)
    (one : ∀ i j k l, Law w r a (join w (slide p i j k l)) ((mid i j).get k l))
    (two : ∀ i j, Law w s c (join w (mid i j)) (q.get i j)) :
    Law (w+w) (r+s) (a+c) (join (w+w) (p.map (join w))) (join w q) := by
  intro b x y h
  rw [run_add]
  apply fits_join.mpr
  intro i j
  have m : Fits (w+w) (join w (mid i j)) (run b a)
      (x+shift w i+r) (y+shift w j+r) := by
    apply fits_join.mpr
    intro k l
    have u := one i j k l _ _ _ (fits_slide h i j k l)
    rw [show x+(shift w i:Int)+r+shift w k = x+shift w i+shift w k+r by omega,
        show y+(shift w j:Int)+r+shift w l = y+shift w j+shift w l+r by omega]
    exact u
  have u := two i j _ _ _ m
  rw [show x+((r+s:Nat):Int)+shift w i = x+shift w i+r+s by omega,
      show y+((r+s:Nat):Int)+shift w j = y+shift w j+r+s by omega]
  exact u

theorem crop {w : Nat} (p : Q (Q Block)) :
    Law (w+w) w 0 (join (w+w) (p.map (join w)))
      (join w (slide p false false true true)) := by
  intro b x y h
  simpa [run,shift] using fits_slide h false false true true

#print axioms SuperCA.Quad.compose
end SuperCA.Quad
