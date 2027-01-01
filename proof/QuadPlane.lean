-- Moving from local contracts to equality of entire infinite boards.
import QuadLaw
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace SuperCA.Quad
open Space Region

def black : Block := fun _ _ => false
def dead : Board := fun _ _ => false

theorem dead_run (t : Nat) : run dead t = dead := by
  induction t with
  | zero => rfl
  | succ t ih => rw [run,ih]; rfl

theorem cone (b a : Board) (x y u v : Int) (t : Nat)
    (h : ∀ i j : Int, -(t:Int) ≤ i → i ≤ t → -(t:Int) ≤ j → j ≤ t →
      b (x+i) (y+j) = a (u+i) (v+j)) :
    run b t x y = run a t u v := by
  induction t generalizing x y u v with
  | zero => simpa [run] using h 0 0 (by omega) (by omega) (by omega) (by omega)
  | succ t ih =>
    rw [run,run]
    apply stepCongr _ _ ⟨x,y⟩ ⟨u,v⟩
    intro i j hi hj
    apply ih
    intro k l hk gk hl gl
    simpa [Int.add_assoc] using h (i+k) (j+l) (by omega) (by omega) (by omega) (by omega)

theorem blank {w r t : Nat} (a : t ≤ r) (c : t+r ≤ w) :
    Law w r t black black := by
  intro b x y h i j hi hj
  have e := cone b dead (x+r+i) (y+r+j) 0 0 t (by
    intro k l hk gk hl gl
    have z := h ((r+i+k:Int).toNat) ((r+j+l:Int).toNat) (by omega) (by omega)
    rw [show x+(((r+i+k:Int).toNat):Int) = x+r+i+k by omega,
        show y+(((r+j+l:Int).toNat):Int) = y+r+j+l by omega] at z
    exact z)
  rw [dead_run] at e
  exact e

def Outside (w : Nat) (x y i j : Int) : Prop :=
  i < x ∨ x+w ≤ i ∨ j < y ∨ y+w ≤ j

structure Exact (w : Nat) (p : Block) (b : Board) (x y : Int) : Prop where
  inside : Fits w p b x y
  outside : ∀ i j : Int, Outside w x y i j → b i j = false

def plane (w : Nat) (p : Block) (x y : Int) : Board := fun i j =>
  if x ≤ i ∧ i < x+w ∧ y ≤ j ∧ j < y+w then p (i-x).toNat (j-y).toNat else false

theorem exact_plane (w : Nat) (p : Block) (x y : Int) :
    Exact w p (plane w p x y) x y := by
  constructor
  · intro i j hi hj
    unfold plane
    split
    · rw [show (x+i-x).toNat=i by omega,show (y+j-y).toNat=j by omega]
    · omega
  · intro i j ho
    unfold Outside at ho
    simp only [plane]
    split
    · omega
    · rfl

theorem Exact.eq {w : Nat} {p : Block} {b : Board} {x y : Int} (h : Exact w p b x y) :
    b = plane w p x y := by
  funext i j
  unfold plane
  split
  · have a := h.inside (i-x).toNat (j-y).toNat (by omega) (by omega)
    rw [show x+((i-x).toNat:Int) = i by omega,show y+((j-y).toNat:Int) = j by omega] at a
    exact a
  · exact h.outside i j (by unfold Outside; omega)

theorem grow {w : Nat} {p : Block} {b : Board} {x y : Int}
    (h : Exact w p b x y) (t : Nat) (i j : Int)
    (off : Outside (w+t+t) (x-t) (y-t) i j) : run b t i j = false := by
  have a := cone b dead i j 0 0 t (by
    intro k l hk gk hl gl
    apply h.outside
    unfold Outside at *
    omega)
  rw [dead_run] at a
  exact a

def corner {α : Type} (zero z : α) (i j : Bool) : Q α :=
  Q.mkAt fun k l => if k = !i ∧ l = !j then z else zero

theorem corner_map {α β : Type} (f : α → β) (zero z : α) (i j : Bool) :
    (corner zero z i j).map f = corner (f zero) (f z) i j := by
  apply Q.ext
  intro k l
  simp only [corner,get_map,get_mkAt]
  split <;> rfl

private theorem between {w a : Nat} {i k : Bool} (ha : a < w)
    (lo : 0 ≤ -(shift w (!i):Int)+shift w k+a)
    (hi : -(shift w (!i):Int)+shift w k+a < w) : k = !i := by
  cases i <;> cases k <;> simp [shift] at * <;> omega

theorem fit_pad {w : Nat} {p : Block} {b : Board} {x y : Int}
    (h : Exact w p b x y) (i j : Bool) :
    Fits (w+w) (join w (corner black p i j)) b (x-shift w (!i)) (y-shift w (!j)) := by
  apply fits_join.mpr
  intro k l
  simp only [corner,get_mkAt]
  split
  · next e => simpa [e.1,e.2] using h.inside
  · next e =>
    intro u v hu hv
    apply h.outside
    unfold Outside
    apply Classical.byContradiction
    intro off
    exact e ⟨between hu (by omega) (by omega),between hv (by omega) (by omega)⟩

theorem full {w r t : Nat} {p : Block} {q : Q Block} {b : Board} {x y : Int}
    (h : Exact w p b x y) (half : r+r=w) (limit : t ≤ r)
    (laws : ∀ i j, Law w r t (join w (corner black p i j)) (q.get i j)) :
    Exact (w+w) (join w q) (run b t) (x-r) (y-r) := by
  constructor
  · apply fits_join.mpr
    intro i j
    have e := laws i j _ _ _ (fit_pad h i j)
    rw [show x-(r:Int)+shift w i = x-shift w (!i)+r by cases i <;> simp [shift] <;> omega,
        show y-(r:Int)+shift w j = y-shift w (!j)+r by cases j <;> simp [shift] <;> omega]
    exact e
  · intro i j off
    apply grow h
    unfold Outside at *
    omega

def surround (w : Nat) (p : Q Block) : Q Block :=
  Q.mkAt fun i j => join w (corner black (p.get i j) i j)

private theorem ring {w a : Nat} {i k : Bool} (ha : a < w)
    (lo : 0 ≤ -(w:Int)+shift (w+w) i+shift w k+a)
    (hi : -(w:Int)+shift (w+w) i+shift w k+a < (w+w:Nat)) : k = !i := by
  cases i <;> cases k <;> simp [shift] at * <;> omega

theorem expand {w : Nat} {p : Q Block} {b : Board} {x y : Int}
    (h : Exact (w+w) (join w p) b x y) :
    Exact ((w+w)+(w+w)) (join (w+w) (surround w p)) b (x-w) (y-w) := by
  constructor
  · apply fits_join.mpr
    intro i j
    simp only [surround,get_mkAt]
    apply fits_join.mpr
    intro k l
    simp only [corner,get_mkAt]
    split
    · next e =>
      have u := fits_join.mp h.inside i j
      rw [e.1,e.2,
          show x-(w:Int)+shift (w+w) i+shift w (!i) = x+shift w i by
            cases i <;> simp [shift] <;> omega,
          show y-(w:Int)+shift (w+w) j+shift w (!j) = y+shift w j by
            cases j <;> simp [shift] <;> omega]
      exact u
    · next e =>
      intro u v hu hv
      apply h.outside
      unfold Outside
      apply Classical.byContradiction
      intro off
      exact e ⟨ring hu (by omega) (by omega),ring hv (by omega) (by omega)⟩
  · intro i j off
    apply h.outside
    unfold Outside at *
    omega

theorem trim {w : Nat} {p : Q Block} {b : Board} {x y : Int}
    (h : Exact ((w+w)+(w+w)) (join (w+w) (surround w p)) b x y) :
    Exact (w+w) (join w p) b (x+w) (y+w) := by
  have e := exact_plane (w+w) (join w p) (x+w) (y+w)
  have v := expand e
  rw [Int.add_sub_cancel,Int.add_sub_cancel] at v
  rw [h.eq.trans v.eq.symm]
  exact e

#print axioms SuperCA.Quad.full
#print axioms SuperCA.Quad.trim
end SuperCA.Quad
