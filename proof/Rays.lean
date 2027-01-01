-- Certified rays obtained from actually occupied chart keys. Each one
-- records a live cell at every multiple of a period, not just a speed
-- admitted by the lattice.
import MosaicInput
import HalfTurn
set_option autoImplicit false
set_option maxHeartbeats 1700000
namespace Region.Mosaic
open Space Layer

def shoots (c : Chart) (q v : P) := decide (
  (v = c.drift ∧ (key c 0 q).band = 0) ∨
  (v = move c c.drift 1 0 ∧ c.hx ≤ ix c q) ∨
  (v = move c c.drift (-1) 0 ∧ ix c q < -c.hx) ∨
  (v = move c c.drift 0 1 ∧ c.hy ≤ iy c q) ∨
  (v = move c c.drift 0 (-1) ∧ iy c q < -c.hy))

theorem growAxis (h i a : Int) (hh : 0 ≤ h)
    (side : (a = 1 ∧ h ≤ i) ∨ (a = -1 ∧ i < -h)) (n : Nat) :
    cap h (i+n*a) = cap h i ∧ idx (i+n*a) = idx i+n := by
  unfold cap idx
  rcases side with ⟨rfl,u⟩|⟨rfl,u⟩ <;> simp only [Int.mul_neg,Int.mul_one] <;>
    (repeat' first | omega | split)

theorem keeps {c : Chart} {q v : P} (hc : valid c = true) (hv : shoots c q v = true)
    (n : Nat) : key c n (sub (tip (q,v) n) (scale n c.drift)) = key c 0 q := by
  obtain ⟨hx,hy,_⟩ := conditions hc
  rw [shoots,decide_eq_true_eq] at hv
  have form (a b : Int) : sub (tip (q,move c c.drift a b) n) (scale n c.drift) =
      move c q (n*a) (n*b) := by
    ext <;> simp only [sub,tip,move,add,scale] <;> grind
  have alongX (a : Int) (e : v = move c c.drift a 0)
      (side : (a = 1 ∧ c.hx ≤ ix c q) ∨ (a = -1 ∧ ix c q < -c.hx)) :
      key c n (sub (tip (q,v) n) (scale n c.drift)) = key c 0 q := by
    obtain ⟨s,d⟩ := growAxis _ _ _ hx side n
    rw [e,form]
    simp only [key,move_ix hc,move_iy hc,Int.mul_zero,Int.add_zero,s,d,move_add,Int.zero_add]
    congr 1
    · congr 1; omega
    · omega
  have alongY (a : Int) (e : v = move c c.drift 0 a)
      (side : (a = 1 ∧ c.hy ≤ iy c q) ∨ (a = -1 ∧ iy c q < -c.hy)) :
      key c n (sub (tip (q,v) n) (scale n c.drift)) = key c 0 q := by
    obtain ⟨s,d⟩ := growAxis _ _ _ hy side n
    rw [e,form]
    simp only [key,move_ix hc,move_iy hc,Int.mul_zero,Int.add_zero,s,d,move_add,Int.zero_add]
    congr 1
    · congr 1; omega
    · omega
  rcases hv with ⟨rfl,h⟩|⟨e,h⟩|⟨e,h⟩|⟨e,h⟩|⟨e,h⟩
  · rw [show sub (tip (q,c.drift) n) (scale n c.drift) = q by
      ext <;> simp [tip,sub,add]]
    simp only [key] at h ⊢
    congr 1
    omega
  · exact alongX _ e (.inl ⟨rfl,h⟩)
  · exact alongX _ e (.inr ⟨rfl,h⟩)
  · exact alongY _ e (.inl ⟨rfl,h⟩)
  · exact alongY _ e (.inr ⟨rfl,h⟩)

def RayAt (b : Board) (p : Nat) (v : P) :=
  ∃ q : P, ∀ n : Nat, onCell (run b (n*p)) (tip (q,v) n)

def has (xs : List P) (c : Chart) (v : P) := xs.any fun q => shoots c q v

theorem rayAt {xs : List P} {w : Region.Spec} {gs : List Guard} {p : Nat}
    (ok : leaf p gs xs w = true) {v : P} (h : has xs w.c v = true) : RayAt (live xs) p v := by
  obtain ⟨q,hq,dir⟩ := List.any_eq_true.mp h
  simp only [leaf,Bool.and_eq_true,beq_iff_eq] at ok
  obtain ⟨⟨⟨start,rfl⟩,test⟩,_⟩ := ok
  have good := Region.verified test
  refine ⟨q,?_⟩
  intro n
  have eq := bodyForm test start (r := 0) good.positive n (tip (q,v) n)
  have early := bodyForm test start (r := 0) good.positive 0 q
  simp only [Nat.zero_add,keeps good.chart dir] at eq
  simp [scale,sub,run] at early
  rw [onCell,eq]
  exact early ▸ (live_spec xs q).mpr hq

structure Wings (b : Board) (p : Nat) (a d : Int) : Prop where
  fixed : RayAt b p ⟨0,0⟩
  along : RayAt b p ⟨2*a,0⟩
  edge : RayAt b p ⟨a,d⟩

def tips (xs : List P) (c : Chart) (a d : Int) :=
  has xs c ⟨0,0⟩ && has xs c ⟨2*a,0⟩ && has xs c ⟨a,d⟩

theorem wings {xs : List P} {w : Region.Spec} {gs : List Guard} {p : Nat}
    (ok : leaf p gs xs w = true) {a d : Int} (h : tips xs w.c a d = true) :
    Wings (live xs) p a d := by
  simp only [tips,Bool.and_eq_true] at h
  exact ⟨rayAt ok h.1.1,rayAt ok h.1.2,rayAt ok h.2⟩

#print axioms Region.Mosaic.wings
end Region.Mosaic
