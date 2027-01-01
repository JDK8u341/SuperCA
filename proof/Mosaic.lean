-- Each leaf is a full, independently growing chart. A moving wall
-- separates two subtrees, with no restriction on their internal axes.
import Guards
set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace Region.Mosaic
open Space
open Layer (proj Separated union union_run union_count)

structure Wall where
  h : P
  level : Int
  hi : Int
  lo : Int
  deriving Inhabited, Repr

def Wall.cut (w : Wall) : Layer.Cut := ⟨w.h,w.level,⟨0,0⟩,none⟩
def Wall.above (w : Wall) : Guard := ⟨⟨-w.h.x,-w.h.y⟩,-w.level,-w.hi⟩
def Wall.below (w : Wall) : Guard := ⟨w.h,w.level-1-2*one w.h,w.lo⟩

theorem above_bound {w : Wall} {b : Board} {n : Nat} (h : Within w.above n b)
    (p : P) (hp : b p.x p.y = true) : w.level+n*w.hi ≤ proj w.h p := by
  have u := h p hp
  simp only [Wall.above,proj,Int.neg_mul,Int.mul_neg] at u
  unfold proj
  omega

theorem below_bound {w : Wall} {b : Board} {n : Nat} (h : Within w.below n b)
    (p : P) (hp : b p.x p.y = true) : proj w.h p + 2*one w.h < w.level+n*w.lo := by
  have u := h p hp
  simp only [Wall.below] at u
  omega

theorem separate {w : Wall} (speed : w.lo ≤ w.hi) {n : Nat} {a b : Board}
    (high : Within w.above n a) (low : Within w.below n b) : Separated w.h a b := by
  intro p q hp hq
  have h := above_bound high p hp
  have l := below_bound low q hq
  have d := Int.mul_le_mul_of_nonneg_left speed (Int.natCast_nonneg n)
  omega

inductive Parts (α : Type) where
  | last (one : α)
  | join (high : Parts α) (wall : Wall) (low : Parts α)
  deriving Inhabited, Repr

abbrev Chain := Parts Region.Spec

def leaf (p : Nat) (gs : List Guard) (xs : List P) (w : Region.Spec) :=
  (w.start == 0) && (w.period == p) && Region.verify xs w && sweep gs w.c (distinct xs) p

def test (p : Nat) (gs : List Guard) (xs : List P) : Chain → Bool
  | .last w => leaf p gs xs w
  | .join w d cs =>
    decide (d.lo ≤ d.hi) &&
    test p (d.above::gs) (Layer.top d.cut xs) w &&
    test p (d.below::gs) (Layer.rest d.cut xs) cs

def atPhase (p r n : Nat) (xs : List P) : Chain → Board
  | .last w => Region.query xs w (r+n*p)
  | .join w d cs =>
    union (atPhase p r n (Layer.top d.cut xs) w)
      (atPhase p r n (Layer.rest d.cut xs) cs)

def coef (r : Nat) : Chain → Poly
  | .last w => w.coef r
  | .join w _ cs => (coef r w).plus (coef r cs)

structure Result (p : Nat) (gs : List Guard) (xs : List P) (cs : Chain) : Prop where
  hp : 0 < p
  bound : ∀ g ∈ gs, ∀ r : Nat, r < p → ∀ n : Nat, Within g n (run (live xs) (r+n*p))
  growth : ∀ r : Nat, r < p → 0 < (coef r cs).second
  board : ∀ r : Nat, r < p → ∀ n : Nat,
    run (live xs) (r+n*p) = atPhase p r n xs cs
  count : ∀ r : Nat, r < p → ∀ n : Nat,
    Population (run (live xs) (r+n*p)) ((coef r cs).eval n)

theorem leaf_ok {p : Nat} {gs : List Guard} {xs : List P} {w : Region.Spec}
    (ok : leaf p gs xs w = true) : Result p gs xs (.last w) := by
  simp only [leaf,Bool.and_eq_true,beq_iff_eq] at ok
  obtain ⟨⟨⟨start,rfl⟩,v⟩,u⟩ := ok
  refine ⟨(Region.verified v).positive,?_,?_,?_,?_⟩
  · intro g hg r hr n
    have act := swept (xs := xs) 0 _ u hg r hr
    rw [Nat.zero_add] at act
    exact bound v start hr act n
  · exact fun r hr => (verify_quadratic v r hr).1
  · exact fun r _ n => verify_board v (r+n*w.period)
  · intro r hr n
    have h := ((verify_quadratic v r hr).2 n).1
    rw [start,Nat.zero_add] at h
    exact h

theorem separated {p : Nat} {gs : List Guard} {xs ys : List P} {c d : Chain} {w : Wall}
    (speed : w.lo ≤ w.hi) (a : Result p (w.above::gs) xs c)
    (b : Result p (w.below::gs) ys d) (t : Nat) :
    Separated w.h (run (live xs) t) (run (live ys) t) := by
  let r := t%p
  let n := t/p
  have hr : r < p := Nat.mod_lt t a.hp
  have e : t = r+n*p := by
    unfold r n
    rw [Nat.mul_comm,Nat.add_comm,Nat.div_add_mod]
  rw [e]
  exact separate speed (a.bound _ (by simp) r hr n) (b.bound _ (by simp) r hr n)

theorem solution {p : Nat} {gs : List Guard} {xs : List P} {cs : Chain}
    (ok : test p gs xs cs = true) : Result p gs xs cs := by
  induction cs generalizing gs xs with
  | last w => exact leaf_ok ok
  | join w d cs ihw ih =>
    simp only [test,Bool.and_eq_true,decide_eq_true_eq] at ok
    have a := ihw ok.1.2
    have b := ih ok.2
    have sep := separated ok.1.1 a b
    refine ⟨a.hp,?_,?_,?_,?_⟩
    · intro g hg r hr n
      rw [Layer.cut_eq d.cut xs,union_run sep]
      intro q hq
      rw [union,Bool.or_eq_true] at hq
      exact hq.elim (a.bound g (by simp [hg]) r hr n q) (b.bound g (by simp [hg]) r hr n q)
    · intro r hr
      have h := a.growth r hr
      simp only [coef,Poly.plus]
      omega
    · intro r hr n
      rw [Layer.cut_eq d.cut xs,union_run sep,a.board r hr n,b.board r hr n]
      rfl
    · intro r hr n
      rw [Layer.cut_eq d.cut xs,union_run sep,coef,eval_plus]
      exact union_count (sep _) (a.count r hr n) (b.count r hr n)

#print axioms Region.Mosaic.solution
end Region.Mosaic
