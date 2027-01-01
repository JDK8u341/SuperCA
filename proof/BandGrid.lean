import BandPull
import Regions
set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace Region.Band
open Road Space

-- Reversing handedness swaps the two lattice coordinates. In both cases
-- division is Euclidean, and the lattice residue is preserved.
structure Grid where
  u : P
  v : P
  deriving Inhabited, Repr

def Grid.chart (g : Grid) : Chart :=
  if det g.u g.v < 0 then ⟨⟨0,0⟩,g.v,g.u,⟨0,0⟩,0,0⟩
  else ⟨⟨0,0⟩,g.u,g.v,⟨0,0⟩,0,0⟩

def Grid.tile (g : Grid) (p : P) : Int × Int :=
  if det g.u g.v < 0 then (iy g.chart p,ix g.chart p)
  else (ix g.chart p,iy g.chart p)

def Grid.slide (g : Grid) (p : P) (a b : Int) :=
  if det g.u g.v < 0 then move g.chart p b a else move g.chart p a b

theorem slide_xy (g : Grid) (p : P) (a b : Int) :
    g.slide p a b = add (add p (scale a g.u)) (scale b g.v) := by
  unfold Grid.slide Grid.chart
  split <;> ext <;> simp [move,add] <;> omega

theorem slide_add (g : Grid) (p : P) (a b s t : Int) :
    g.slide (g.slide p a b) s t = g.slide p (a+s) (b+t) := by
  simp only [Grid.slide]
  split <;> exact move_add _ _ _ _ _ _

theorem slide_zero (g : Grid) (p : P) : g.slide p 0 0 = p := by
  rw [slide_xy]
  ext <;> simp [add,scale]

theorem slide_tile {g : Grid} (hg : Region.valid g.chart = true) (p : P) (a b : Int) :
    g.tile (g.slide p a b) = ((g.tile p).1+a,(g.tile p).2+b) := by
  simp only [Grid.slide,Grid.tile]
  split <;> simp only [move_ix hg,move_iy hg]

theorem near_tile {g : Grid} (hg : Region.valid g.chart = true) (p e : P)
    (hx : -1 ≤ e.x ∧ e.x ≤ 1) (hy : -1 ≤ e.y ∧ e.y ≤ 1) :
    Near (g.tile p).1 (g.tile (add p e)).1 ∧ Near (g.tile p).2 (g.tile (add p e)).2 := by
  have h := closeUnit hg p e hx hy
  unfold Grid.tile
  split
  · exact ⟨h.2,h.1⟩
  · exact h

structure Model where
  grid : Grid
  plan : Plan
  deriving Inhabited, Repr

def Model.ok (m : Model) := Region.valid m.grid.chart && valid m.plan

def basePoint (m : Model) (n : Int) (p : P) : P :=
  let (i,j) := m.grid.tile p
  let (s,t) := fold2 m.plan n i j
  m.grid.slide p (s-i) (t-j)

theorem folded {m : Model} (hm : m.ok = true) (n : Int) (p : P) :
    m.grid.tile (basePoint m n p) =
      fold2 m.plan n (m.grid.tile p).1 (m.grid.tile p).2 := by
  rw [Model.ok,Bool.and_eq_true] at hm
  simp only [basePoint,slide_tile hm.1]
  apply Prod.ext <;> dsimp only <;> omega

theorem slide_copy {m : Model} (hg : Region.valid m.grid.chart = true)
    (k : Int) (p : P) (a b : Int)
    (h : fold2 m.plan k (m.grid.tile p).1 (m.grid.tile p).2 =
        fold2 m.plan (k-1) ((m.grid.tile p).1-a) ((m.grid.tile p).2-b)) :
    basePoint m k p = basePoint m (k-1) (m.grid.slide p (-a) (-b)) := by
  simp only [basePoint,slide_tile hg,slide_add,← Int.sub_eq_add_neg,h]
  congr 1 <;> omega

theorem patch {m : Model} (hm : m.ok = true) {n : Int} (hn : 1 ≤ n) (p : P) :
    ∃ q : P, ∀ e : P, -1 ≤ e.x ∧ e.x ≤ 1 → -1 ≤ e.y ∧ e.y ≤ 1 →
      ∀ k : Int, Age 1 n k →
        basePoint m k (add p e) = basePoint m (k-1) (add q e) := by
  rw [Model.ok,Bool.and_eq_true] at hm
  obtain ⟨a,b,h⟩ := pullPlan hm.2 hn (m.grid.tile p).1 (m.grid.tile p).2
  refine ⟨m.grid.slide p (-a) (-b),?_⟩
  intro e hx hy k hk
  obtain ⟨x,y⟩ := near_tile hm.1 p e hx hy
  have s : add (m.grid.slide p (-a) (-b)) e = m.grid.slide (add p e) (-a) (-b) := by
    simp only [slide_xy]
    ext <;> simp only [add] <;> omega
  rw [s]
  exact slide_copy hm.1 k (add p e) a b (h _ _ x y k hk)

-- A phase board is consulted only at normalized points.
def picture (m : Model) (period : Nat) (f : Nat → Board) (t : Nat) : Board :=
  fun x y =>
    let q := basePoint m (t/period : Nat) ⟨x,y⟩
    f (t%period) q.x q.y

theorem transition {m : Model} (hm : m.ok = true) {period : Nat} (hp : 0 < period)
    (f : Nat → Board) (s : Nat) (prev : step (picture m period f s) = picture m period f (s+1)) :
    step (picture m period f (s+period)) = picture m period f (s+period+1) := by
  funext x y
  let p : P := ⟨x,y⟩
  let n : Int := ((s/period : Nat) : Int)+1
  have h0 := Int.natCast_nonneg (s/period)
  obtain ⟨q,h⟩ := patch hm (n := n) (by unfold n; omega) p
  have copy (r : Nat) (hr : s ≤ r ∧ r ≤ s+1) (e : P)
      (hx : -1 ≤ e.x ∧ e.x ≤ 1) (hy : -1 ≤ e.y ∧ e.y ≤ 1) :
      picture m period f (r+period) (p.x+e.x) (p.y+e.y) =
      picture m period f r (q.x+e.x) (q.y+e.y) := by
    have hdiv : Age 1 n (((r+period)/period : Nat) : Int) := by
      have bound := wrapRange s period hp
      have l := Nat.div_le_div_right (c := period) hr.1
      have u := Nat.div_le_div_right (c := period) hr.2
      unfold Age n
      rw [Nat.add_div_right r hp,Int.natCast_add,Int.natCast_one]
      omega
    have eq := h e hx hy _ hdiv
    rw [Nat.add_div_right r hp,Int.natCast_add,Int.natCast_one,Int.add_sub_cancel] at eq
    simp only [picture,Nat.add_mod_right,Nat.add_div_right _ hp,Int.natCast_add,Int.natCast_one]
    simp only [add] at eq
    rw [eq]
  have first := stepCongr (picture m period f (s+period)) (picture m period f s) p q
    (fun i j hi hj => copy s (by omega) ⟨i,j⟩ hi hj)
  have last := copy (s+1) (by omega) ⟨0,0⟩ (by simp) (by simp)
  simp only [Int.add_zero] at last
  rw [show s+period+1=s+1+period by omega]
  exact first.trans ((congrFun (congrFun prev q.x) q.y).trans last.symm)

theorem induction_all {m : Model} (hm : m.ok = true) {period : Nat} (hp : 0 < period)
    {f : Nat → Board} (early : ∀ r : Nat, r < period →
      step (picture m period f r) = picture m period f (r+1)) (s : Nat) :
    step (picture m period f s) = picture m period f (s+1) := by
  induction s using Nat.strongRecOn with
  | ind s ih =>
    by_cases small : s < period
    · exact early s small
    · have h := transition hm hp f (s-period) (ih _ (by omega))
      rwa [Nat.sub_add_cancel (by omega)] at h

#print axioms Region.Band.induction_all
end Region.Band
