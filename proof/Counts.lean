import Fibres
import Regions
set_option autoImplicit false
set_option maxHeartbeats 1800000
namespace Region
open Space

structure Poly where
  base : Nat
  first : Nat
  second : Nat
  deriving Repr, DecidableEq, Inhabited

def Poly.plus (a b : Poly) : Poly :=
  ⟨a.base+b.base, a.first+b.first, a.second+b.second⟩

def choose2 (n : Nat) := n*(n-1)/2

def Poly.eval (p : Poly) (n : Nat) := p.base + p.first*n + p.second*choose2 n

theorem twiceTri (m : Nat) : 2 * ((m+1)*(m+2)/2) = (m+1)*(m+2) := by
  have := triLen m
  omega

theorem twiceChoose (n : Nat) : 2 * choose2 n + n = n*n := by
  match n with
  | 0 | 1 => rfl
  | m+2 =>
    unfold choose2
    rw [show m+2-1 = m+1 by omega,Nat.mul_comm (m+2) (m+1),twiceTri]
    grind

theorem choose_succ (n : Nat) : choose2 (n+1) = choose2 n + n := by
  have a := twiceChoose (n+1)
  have b := twiceChoose n
  rw [show (n+1)*(n+1) = n*n + 2*n + 1 by grind] at a
  omega

theorem eval_plus (a b : Poly) (n : Nat) :
    (a.plus b).eval n = a.eval n + b.eval n := by
  simp only [Poly.plus,Poly.eval]
  grind

theorem quadratic (p : Poly) (n : Nat) :
    p.eval (n+2) + p.eval n = 2*p.eval (n+1) + p.second := by
  unfold Poly.eval
  rw [choose_succ (n+1),choose_succ]
  grind

def weights (x y e : Bool) (m : Nat) : Poly :=
  if x && y then
    if e then ⟨m+1,1,0⟩ else ⟨(m+1)*(m+2)/2,m+2,1⟩
  else if x || y then
    if e then ⟨1,0,0⟩ else ⟨m+1,1,0⟩
  else if e then ⟨0,0,0⟩ else ⟨1,0,0⟩

theorem triPoly (m n : Nat) :
    (m+n+1)*(m+n+2)/2 = (m+1)*(m+2)/2 + (m+2)*n + choose2 n := by
  have a := twiceChoose n
  have b := twiceTri (m+n)
  have d := twiceTri m
  have e : (m+n+1)*(m+n+2) = (m+1)*(m+2) + 2*((m+2)*n) + n*(n-1) := by
    cases n <;> simp <;> grind
  have h : n*(n-1)+n = n*n := by cases n <;> simp <;> grind
  omega

theorem weights_spec (x y e : Bool) (m n : Nat) :
    pointCount x y e (m+n) = (weights x y e m).eval n := by
  cases x <;> cases y <;> cases e <;>
    simp [pointCount,weights,Poly.eval,triPoly] <;> omega

def weight (c : Chart) (k : Key) :=
  weights (fx c k) (fy c k) (edge k) (span0 c k)
def total (c : Chart) (ks : List Key) : Poly :=
  ks.foldr (fun k p => (weight c k).plus p) ⟨0,0,0⟩
def decode (c : Chart) (n : Nat) (ks : List Key) :=
  ks.flatMap fun k => fibre c k n
def located (c : Chart) (n : Nat) (ks : List Key) :=
  (decode c n ks).map fun p => add p (scale n c.drift)

theorem decodeLen (c : Chart) (n : Nat) (ks : List Key) :
    (decode c n ks).length = (total c ks).eval n := by
  induction ks with
  | nil => simp [decode,total,Poly.eval]
  | cons k ks ih =>
    change (fibre c k n ++ decode c n ks).length =
      ((weight c k).plus (total c ks)).eval n
    rw [List.length_append,ih,eval_plus]
    simp only [fibre,domain,List.length_map,coordsLen,weights_spec,weight]

theorem locatedLen (c : Chart) (n : Nat) (ks : List Key) :
    (located c n ks).length = (total c ks).eval n := by
  rw [located,List.length_map,decodeLen]

def Correct (c : Chart) (ks : List Key) :=
  ks.Nodup ∧ ∀ k ∈ ks, good c k = true

theorem locatedND {c : Chart} (hc : valid c = true) {ks : List Key} (h : Correct c ks)
    (n : Nat) : (located c n ks).Nodup := by
  apply mapND
  · apply flatND _ h.1 (fun k _ => fibreND hc k n)
    intro a ha b hb p h₁ h₂
    exact ((fibre_spec hc (h.2 a ha) n p).mp h₁).symm.trans
      ((fibre_spec hc (h.2 b hb) n p).mp h₂)
  · intro a b e
    have x := congrArg P.x e
    have y := congrArg P.y e
    simp only [add] at x y
    ext <;> omega

theorem located_spec {c : Chart} (hc : valid c = true) {ks : List Key} (h : Correct c ks)
    (n : Nat) (p : P) :
    p ∈ located c n ks ↔ key c n (sub p (scale n c.drift)) ∈ ks := by
  unfold located decode
  rw [List.mem_map]
  constructor
  · rintro ⟨z,hz,rfl⟩
    rw [show sub (add z (scale n c.drift)) (scale n c.drift) = z by
      ext <;> simp [sub,add]]
    obtain ⟨k,hk,hz⟩ := List.mem_flatMap.mp hz
    rw [(fibre_spec hc (h.2 _ hk) n z).mp hz]
    exact hk
  · intro hm
    exact ⟨sub p (scale n c.drift),List.mem_flatMap.mpr
      ⟨_,hm,in_own_fibre hc n _⟩,by ext <;> simp [add,sub]⟩

-- Cardinality is defined without any finiteness assumptions on the plane.
def Population (b : Board) (n : Nat) : Prop :=
  ∃ xs : List P, xs.Nodup ∧ xs.length = n ∧ ∀ p : P, b p.x p.y = true ↔ p ∈ xs

theorem population_unique {b : Board} {m n : Nat} (a : Population b m) (d : Population b n) :
    m = n := by
  obtain ⟨xs,hx,rfl,ex⟩ := a
  obtain ⟨ys,hy,rfl,ey⟩ := d
  exact Nat.le_antisymm (hx.length_le_of_subset (fun {p} hp => (ey p).mp ((ex p).mpr hp)))
    (hy.length_le_of_subset (fun {p} hp => (ex p).mp ((ey p).mpr hp)))

def dictionary (ph : Nat → List Key) : Table :=
  fun r k => (ph r).any (fun z => decide (k = z))

theorem exactCount {c : Chart} (hc : valid c = true) (period : Nat) (ph : Nat → List Key)
    (t : Nat) (hk : Correct c (ph (t%period))) :
    Population (frame c period (dictionary ph) t) ((total c (ph (t%period))).eval (t/period)) := by
  refine ⟨located c (t/period) (ph (t%period)),locatedND hc hk _,locatedLen _ _ _,?_⟩
  intro p
  rw [located_spec hc hk]
  change ((ph (t%period)).any fun z => decide (worldKey c t period p = z)) = true ↔
    worldKey c t period p ∈ ph (t%period)
  rw [List.any_eq_true]
  constructor
  · rintro ⟨z,hz,e⟩
    exact of_decide_eq_true e ▸ hz
  · exact fun h => ⟨_,h,decide_eq_true rfl⟩

#print axioms Region.exactCount
end Region
