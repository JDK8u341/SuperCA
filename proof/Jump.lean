import Space
set_option autoImplicit false
namespace Jump
open Space

-- A mathematical interface for the geometric branch. A concrete backend
-- must establish all three equalities for its own intra-round decoder.
structure Plan where
  span : Nat → Nat
  pos : ∀ i, 0 < span i
  growth : ∀ i, 2 * span i ≤ span (i+1)
  decode : Nat → Nat → Board

def start (p : Plan) : Nat → Nat
  | 0 => 0
  | i+1 => start p i + p.span i

structure Valid (p : Plan) (b : Board) : Prop where
  init : p.decode 0 0 = b
  inside : ∀ i r, r+1 < p.span i → p.decode i (r+1) = step (p.decode i r)
  boundary : ∀ i, p.decode (i+1) 0 = step (p.decode i (p.span i - 1))

theorem withinRound (p : Plan) (b : Board) (ok : Valid p b) (i : Nat)
    (h : p.decode i 0 = run b (start p i)) (r : Nat) (hr : r < p.span i) :
    p.decode i r = run b (start p i+r) := by
  induction r with
  | zero => exact h
  | succ r ih =>
    rw [ok.inside i r hr,ih (by omega),Nat.add_succ,run]

theorem boundaries (p : Plan) (b : Board) (ok : Valid p b) (i : Nat) :
    p.decode i 0 = run b (start p i) := by
  induction i with
  | zero => exact ok.init
  | succ i ih =>
    have h := p.pos i
    have t := withinRound p b ok i ih (p.span i - 1) (by omega)
    rw [ok.boundary,t,start,show start p i+p.span i=start p i+(p.span i-1)+1 by omega,run]

-- A 'fuel' unit permits one skipped round, not one generation.
def seek (p : Plan) : Nat → Nat → Nat → Option Board
  | 0,i,t => if t < p.span i then some (p.decode i t) else none
  | n+1,i,t =>
    if t < p.span i then some (p.decode i t)
    else seek p n (i+1) (t-p.span i)

theorem seekExact (p : Plan) (b : Board) (ok : Valid p b)
    (fuel i t : Nat) (h : t < p.span i * 2^fuel) :
    seek p fuel i t = some (run b (start p i+t)) := by
  induction fuel generalizing i t with
  | zero =>
    simp only [Nat.pow_zero,Nat.mul_one] at h
    rw [seek,ite_eq_left h,withinRound p b ok i (boundaries p b ok i) t h]
  | succ n ih =>
    rw [seek]
    split
    · rename_i ht
      rw [withinRound p b ok i (boundaries p b ok i) t ht]
    · rename_i ht
      have hg := Nat.mul_le_mul_right (2^n) (p.growth i)
      rw [Nat.pow_succ,← Nat.mul_assoc] at h
      rw [Nat.mul_assoc] at hg
      rw [ih _ _ (by omega), start,show start p i + p.span i + (t - p.span i) =
        start p i + t by omega]

theorem jump64 (p : Plan) (b : Board) (ok : Valid p b)
    (t : Nat) (ht : t < 2^64) :
    seek p 64 0 t = some (run b t) := by
  have hs : 1 ≤ p.span 0 := p.pos 0
  have hh := Nat.mul_le_mul_right (2^64) hs
  rw [seekExact p b ok 64 0 t (by omega),start,Nat.zero_add]

-- A local independence lemma: no output neighborhood sees two distinct
-- nonempty parts, so evolving the union equals union of evolved parts.
def merge (a b : Board) : Board := fun x y => a x y || b x y
def emptyNear (a : Board) (x y : Int) : Prop :=
  ∀ u v, x-1 ≤ u → u ≤ x+1 → y-1 ≤ v → v ≤ y+1 → a u v = false

theorem leftOnly (a b : Board) (x y : Int) (hb : emptyNear b x y) :
    step (merge a b) x y = merge (step a) (step b) x y := by
  simp only [step,merge]
  repeat rw [hb _ _ (by omega) (by omega) (by omega) (by omega)]
  simp only [Bool.or_false,
    show nextBit false false false false false false false false false = false by rfl]

theorem independent (a b : Board) (h : ∀ x y, emptyNear b x y ∨ emptyNear a x y) :
    step (merge a b) = merge (step a) (step b) := by
  have comm (c d : Board) : merge c d = merge d c := by
    funext x y
    exact Bool.or_comm _ _
  funext x y
  rcases h x y with hb|ha
  · exact leftOnly a b x y hb
  · rw [comm a b,comm (step a) (step b)]
    exact leftOnly b a x y ha

#print axioms independent
#print axioms jump64
end Jump
