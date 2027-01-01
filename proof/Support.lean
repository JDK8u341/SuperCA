import Overlay
set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace Region.Layer
open Space

-- An upper bound on the forward speed of every support line.
def Dominated (period : Nat) (b : Board) (h : P) (s : Int) : Prop :=
  ∀ r : Nat, r < period → ∀ n : Nat, ∀ p : P, run b (r+n*period) p.x p.y = true →
    ∃ q : P, run b r q.x q.y = true ∧ proj h p ≤ proj h q + n*s

def cone (c : Chart) (h : P) (s : Int) := decide (
  proj h c.drift ≤ s ∧
  proj h c.drift + proj h c.u ≤ s ∧ proj h c.drift - proj h c.u ≤ s ∧
  proj h c.drift + proj h c.v ≤ s ∧ proj h c.drift - proj h c.v ≤ s)

theorem axis_back (h i : Int) (hh : 0 ≤ h) (hi : h < idx i) :
    ∃ a : Int, (a = -1 ∨ a = 1) ∧ cap h (i+a) = cap h i ∧ idx (i+a) = idx i - 1 := by
  refine ⟨if i < 0 then 1 else -1,?_⟩
  unfold idx at hi
  unfold cap idx
  repeat' first | omega | split

theorem proj_move (h : P) (c : Chart) (p : P) (a b : Int) :
    proj h (move c p a b) = proj h p + a*proj h c.u + b*proj h c.v := by
  simp only [proj,move,add,scale]
  grind

theorem reduce {c : Chart} (hc : valid c = true) (h : P) {s : Int} (hcne : cone c h s = true)
    (n : Int) (hn : 0 ≤ n) (p : P) :
    ∃ q : P, key c (n+1) p = key c n q ∧
      proj h p + proj h c.drift ≤ proj h q + s := by
  obtain ⟨hx,hy,_⟩ := conditions hc
  simp only [cone,decide_eq_true_eq] at hcne
  by_cases lx : c.hx < idx (ix c p)
  · obtain ⟨a,ha,hcap,hidx⟩ := axis_back _ _ hx lx
    refine ⟨move c p a 0,?_,?_⟩
    · simp only [key,move_ix hc,move_iy hc,Int.add_zero,hcap,hidx,move_add,Int.zero_add]
      congr 1
      · congr 1; omega
      · omega
    · rw [proj_move]
      rcases ha with rfl|rfl <;> simp <;> omega
  by_cases ly : c.hy < idx (iy c p)
  · obtain ⟨a,ha,hcap,hidx⟩ := axis_back _ _ hy ly
    refine ⟨move c p 0 a,?_,?_⟩
    · simp only [key,move_ix hc,move_iy hc,Int.add_zero,hcap,hidx,move_add,Int.zero_add]
      congr 1
      · congr 1; omega
      · omega
    · rw [proj_move]
      rcases ha with rfl|rfl <;> simp <;> omega
  · refine ⟨p,?_,by omega⟩
    simp only [key,Chart.pad]
    congr 1
    omega

theorem boundedKey {c : Chart} (hc : valid c = true) (h : P) {s : Int}
    (hcne : cone c h s = true) (n : Nat) (p : P) :
    ∃ q : P, key c n (sub p (scale n c.drift)) = key c 0 q ∧
      proj h p ≤ proj h q + n*s := by
  suffices ∀ z : P, ∃ q : P, key c n z = key c 0 q ∧
      proj h z + n*proj h c.drift ≤ proj h q + n*s by
    obtain ⟨q,e,l⟩ := this (sub p (scale n c.drift))
    refine ⟨q,e,?_⟩
    have eq : proj h (sub p (scale n c.drift)) + n*proj h c.drift = proj h p := by
      simp only [proj,sub,scale]; grind
    rw [eq] at l
    exact l
  clear p
  induction n with
  | zero => intro z; exact ⟨z,rfl,by simp⟩
  | succ n ih =>
    intro z
    obtain ⟨u,hu,le⟩ := reduce hc h hcne n (Int.natCast_nonneg _) z
    obtain ⟨q,hq,up⟩ := ih u
    refine ⟨q,hu.trans hq,?_⟩
    simp only [Int.natCast_add,Int.natCast_one,Int.add_mul,Int.one_mul]
    omega

theorem bodyForm {seed : List P} {w : Spec} (ok : verify seed w = true)
    (start : w.start = 0) {r : Nat} (hr : r < w.period) (n : Nat) (p : P) :
    run (live seed) (r+n*w.period) p.x p.y =
    dictionary (ph seed w) r (key w.c n (sub p (scale n w.c.drift))) := by
  have v := verified ok
  have e := all_future v (r+n*w.period)
  rw [start,Nat.zero_add] at e
  rw [e]
  simp only [tailFrame,frame,worldKey,relative,Nat.add_mul_mod_self_right,
    Nat.mod_eq_of_lt hr,Nat.add_mul_div_right _ _ v.positive,Nat.div_eq_of_lt hr,Nat.zero_add]

theorem body_bound {seed : List P} {w : Spec} (ok : verify seed w = true)
    (start : w.start = 0) (h : P) (s : Int) (hc : cone w.c h s = true) :
    Dominated w.period (live seed) h s := by
  intro r hr n p hp
  obtain ⟨q,e,l⟩ := boundedKey (verified ok).chart h hc n p
  refine ⟨q,?_,l⟩
  rw [bodyForm ok start hr,e] at hp
  have z := bodyForm ok start hr 0 q
  simp only [Nat.zero_mul,Nat.add_zero,Int.natCast_zero] at z
  rw [z,show sub q (scale 0 w.c.drift) = q by ext <;> simp [sub,scale]]
  exact hp

theorem motion_bound {a : Board} {period : Nat} {v : P}
    (wrap : run a period = shift v a) (h : P) (s : Int) (slow : proj h v ≤ s) :
    Dominated period a h s := by
  intro r _ n p hp
  rw [period_run wrap] at hp
  refine ⟨sub p (scale n v),hp,?_⟩
  have eq : proj h (sub p (scale n v)) + n*proj h v = proj h p := by
    simp only [proj,sub,scale]; grind
  have := Int.mul_le_mul_of_nonneg_left slow (Int.natCast_nonneg n)
  omega

theorem apart_bound {a b : Board} {period : Nat} {h : P} {s : Int}
    (sep : ∀ t : Nat, Apart (run a t) (run b t))
    (ha : Dominated period a h s) (hb : Dominated period b h s) :
    Dominated period (union a b) h s := by
  intro r hr n p hp
  rw [apart_run sep,union,Bool.or_eq_true] at hp
  rcases hp with hx|hy
  · obtain ⟨q,hq,le⟩ := ha r hr n p hx
    exact ⟨q,by rw [apart_run sep,union,Bool.or_eq_true]; exact Or.inl hq,le⟩
  · obtain ⟨q,hq,le⟩ := hb r hr n p hy
    exact ⟨q,by rw [apart_run sep,union,Bool.or_eq_true]; exact Or.inr hq,le⟩

theorem union_bound {a b : Board} {period : Nat} {h k : P} {s : Int}
    (sep : ∀ t : Nat, Separated k (run a t) (run b t))
    (ha : Dominated period a h s) (hb : Dominated period b h s) :
    Dominated period (union a b) h s :=
  apart_bound (fun t => patch_side (sep t)) ha hb

theorem forever {a b : Board} {period : Nat} {v h : P}
    (hp : 0 < period) (wrap : run a period = shift v a)
    (low : Dominated period b h (proj h v))
    (early : ∀ r : Nat, r < period → Separated h (run a r) (run b r)) (t : Nat) :
    Separated h (run a t) (run b t) := by
  let n := t/period
  let r := t%period
  have hr : r < period := Nat.mod_lt _ hp
  have et : t = r+n*period := by
    unfold n r
    rw [Nat.mul_comm,Nat.add_comm,Nat.div_add_mod]
  rw [et,period_run wrap]
  intro p q ha hb
  obtain ⟨z,hz,l⟩ := low r hr n q hb
  have f := early r hr (sub p (scale n v)) z ha hz
  have eq : proj h (sub p (scale n v)) + n*proj h v = proj h p := by
    simp only [proj,sub,scale]; grind
  omega

#print axioms Region.Layer.forever
end Region.Layer
