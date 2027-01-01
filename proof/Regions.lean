import Life
import Lattice
set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace Region
open Space

abbrev Table := Nat → Key → Bool

def relative (c : Chart) (t period : Nat) (p : P) : P :=
  sub p (scale (t/period : Nat) c.drift)

def worldKey (c : Chart) (t period : Nat) (p : P) : Key :=
  key c (t/period : Nat) (relative c t period p)

def frame (c : Chart) (period : Nat) (f : Table) (t : Nat) : Board :=
  fun x y => f (t%period) (worldKey c t period ⟨x,y⟩)

theorem wrapRange (s period : Nat) (hp : 0 < period) :
    s/period ≤ (s+1)/period ∧ (s+1)/period ≤ s/period + 1 := by
  constructor
  · exact Nat.div_le_div_right (by omega)
  · rw [← Nat.add_div_right s hp]
    exact Nat.div_le_div_right (by omega)

def earlier (c : Chart) (p : P) (a b : Int) := move c (sub p c.drift) a b

theorem atCopy {c : Chart} {period : Nat} (hp : 0 < period)
    (f : Table) (s : Nat) (p q e : P) (a b : Int)
    (h : ∀ z : P, Close c p z → ∀ n : Int, 0 ≤ n →
      key c (n+1) z = key c n (move c z a b))
    (hc : Close c p (relative c (s+period) period (add q e))) :
    frame c period f (s+period) (q.x+e.x) (q.y+e.y) =
      frame c period f s ((earlier c q a b).x+e.x) ((earlier c q a b).y+e.y) := by
  have eq : move c (relative c (s+period) period (add q e)) a b =
      relative c s period (add (earlier c q a b) e) := by
    ext <;> simp only [earlier,relative,move,add,sub,scale,Nat.add_div_right _ hp,
      Int.natCast_add,Int.natCast_one] <;> grind
  change f ((s+period)%period) (key c ((s+period)/period : Nat)
    (relative c (s+period) period (add q e))) =
    f (s%period) (key c (s/period : Nat) (relative c s period (add (earlier c q a b) e)))
  rw [Nat.add_mod_right,Nat.add_div_right _ hp,Int.natCast_add,Int.natCast_one,
    h _ hc _ (Int.natCast_nonneg _),eq]

-- Both the nine inputs and the output can be copied from one earlier
-- transition. This explicitly accounts for the drift at the phase wrap.
theorem localCopy {c : Chart} {period : Nat} (hc : valid c = true) (hp : 0 < period)
    (f : Table) (s : Nat) (q : P) :
    ∃ r : P, (∀ i j : Int, -1 ≤ i ∧ i ≤ 1 → -1 ≤ j ∧ j ≤ 1 →
      frame c period f (s+period) (q.x+i) (q.y+j) = frame c period f s (r.x+i) (r.y+j)) ∧
      frame c period f (s+period+1) q.x q.y = frame c period f (s+1) r.x r.y := by
  let p := relative c (s+period) period q
  obtain ⟨a,b,h⟩ := pull hc p
  refine ⟨earlier c q a b,?_,?_⟩
  · intro i j hi hj
    apply atCopy hp f s p q ⟨i,j⟩ a b h
    rw [show relative c (s+period) period (add q ⟨i,j⟩) = add p ⟨i,j⟩ by
          ext <;> simp [relative,p,add,sub] <;> omega]
    exact closeUnit hc p ⟨i,j⟩ hi hj
  · rw [show s+period+1 = s+1+period by omega]
    have e : Close c p (relative c (s+1+period) period (add q ⟨0,0⟩)) := by
      rw [show add q ⟨0,0⟩ = q by ext <;> simp [add]]
      have w := wrapRange (s+period) period hp
      rw [show s+1+period = s+period+1 by omega]
      apply closeWrap hc q
      omega
    simpa using atCopy hp f (s+1) p q ⟨0,0⟩ a b h e

theorem stepCongr (u v : Board) (q r : P)
    (h : ∀ i j : Int, -1 ≤ i ∧ i ≤ 1 → -1 ≤ j ∧ j ≤ 1 →
      u (q.x+i) (q.y+j) = v (r.x+i) (r.y+j)) :
    step u q.x q.y = step v r.x r.y := by
  have z : -1 ≤ (0:Int) ∧ (0:Int) ≤ 1 := by omega
  have p : -1 ≤ (1:Int) ∧ (1:Int) ≤ 1 := by omega
  have n : -1 ≤ (-1:Int) ∧ (-1:Int) ≤ 1 := by omega
  unfold step
  simp only [Int.sub_eq_add_neg,
    show u q.x q.y = v r.x r.y from by simpa using h 0 0 z z,
    show u q.x (q.y+ -1) = v r.x (r.y+ -1) from by simpa using h 0 (-1) z n,
    show u q.x (q.y+1) = v r.x (r.y+1) from by simpa using h 0 1 z p,
    show u (q.x+ -1) q.y = v (r.x+ -1) r.y from by simpa using h (-1) 0 n z,
    show u (q.x+1) q.y = v (r.x+1) r.y from by simpa using h 1 0 p z,
    h (-1) (-1) n n,h (-1) 1 n p,h 1 (-1) p n,h 1 1 p p]

theorem advance {c : Chart} {period : Nat} {f : Table}
    (hc : valid c = true) (hp : 0 < period)
    (base : ∀ t : Nat, t < period →
      step (frame c period f t) = frame c period f (t+1)) (t : Nat) :
    step (frame c period f t) = frame c period f (t+1) := by
  induction t using Nat.strongRecOn with
  | ind t ih =>
    by_cases ht : t < period
    · exact base t ht
    let s := t-period
    have prev := ih s (by omega)
    rw [show t = s+period by omega]
    funext x y
    obtain ⟨r,h,hout⟩ := localCopy hc hp f s ⟨x,y⟩
    exact (stepCongr _ _ ⟨x,y⟩ r h).trans
      ((congrFun (congrFun prev r.x) r.y).trans hout.symm)

-- Verification of the first period and its endpoint suffices for *all*
-- natural times. Table values are completely arbitrary in this theorem.
theorem certified {c : Chart} {period : Nat} {f : Table} {seed : Board}
    (hc : valid c = true) (hp : 0 < period) (init : seed = frame c period f 0)
    (base : ∀ t : Nat, t < period →
      step (frame c period f t) = frame c period f (t+1)) (t : Nat) :
    run seed t = frame c period f t := by
  induction t with
  | zero => exact init
  | succ t ih => rw [run,ih,advance hc hp base]

#print axioms Region.certified
end Region
