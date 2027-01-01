-- A chart expands only in the directions that occur at its saturated
-- coordinates. A half-plane bound on the occupied keys is therefore
-- stronger than a bound obtained from the full five candidate velocities.
import LayerInput
set_option autoImplicit false
set_option maxHeartbeats 1800000
namespace Region.Mosaic
open Space Layer

structure Guard where
  h : P
  bound : Int
  rate : Int
  deriving Inhabited, Repr

def allows (g : Guard) (c : Chart) (k : Key) := decide (
  proj g.h c.drift ≤ g.rate ∧
  (ix c k.base = c.hx → proj g.h c.drift + proj g.h c.u ≤ g.rate) ∧
  (ix c k.base = -1-c.hx → proj g.h c.drift - proj g.h c.u ≤ g.rate) ∧
  (iy c k.base = c.hy → proj g.h c.drift + proj g.h c.v ≤ g.rate) ∧
  (iy c k.base = -1-c.hy → proj g.h c.drift - proj g.h c.v ≤ g.rate))

theorem face (h i : Int) (hh : 0 ≤ h) (hi : h < idx i) :
    ∃ a : Int, ((a = -1 ∧ cap h i = h) ∨ (a = 1 ∧ cap h i = -1-h)) ∧
    cap h (i+a) = cap h i ∧ idx (i+a) = idx i - 1 := by
  refine ⟨if i < 0 then 1 else -1,?_⟩
  unfold cap idx at *
  repeat' first | omega | split at *

theorem decrease {c : Chart} (hc : valid c = true) (g : Guard)
    (n : Nat) (p : P) (h : allows g c (key c (n+1) p) = true) :
    ∃ q : P, key c (n+1) p = key c n q ∧
      proj g.h p + proj g.h c.drift ≤ proj g.h q + g.rate := by
  obtain ⟨hx,hy,_⟩ := conditions hc
  rw [allows,decide_eq_true_eq,show (n:Int)+1 = ((n+1 : Nat) : Int) by omega,key_ix hc,key_iy hc] at h
  by_cases lx : c.hx < idx (ix c p)
  · obtain ⟨a,ha,hcap,hidx⟩ := face _ _ hx lx
    refine ⟨move c p a 0,?_,?_⟩
    · simp only [key,move_ix hc,move_iy hc,Int.add_zero,hcap,hidx,move_add,Int.zero_add]
      congr 1
      · congr 1; omega
      · omega
    · rw [proj_move]
      rcases ha with ⟨rfl,e⟩|⟨rfl,e⟩
      · have := h.2.1 e
        simp; omega
      · have := h.2.2.1 e
        simp; omega
  by_cases ly : c.hy < idx (iy c p)
  · obtain ⟨a,ha,hcap,hidx⟩ := face _ _ hy ly
    refine ⟨move c p 0 a,?_,?_⟩
    · simp only [key,move_ix hc,move_iy hc,Int.add_zero,hcap,hidx,move_add,Int.zero_add]
      congr 1
      · congr 1; omega
      · omega
    · rw [proj_move]
      rcases ha with ⟨rfl,e⟩|⟨rfl,e⟩
      · have := h.2.2.2.1 e
        simp; omega
      · have := h.2.2.2.2 e
        simp; omega
  · refine ⟨p,?_,by have := h.1; omega⟩
    simp only [key,Chart.pad]
    congr 1
    omega

def holds (g : Guard) (c : Chart) (xs : List P) : Bool :=
  xs.all fun p => decide (proj g.h p ≤ g.bound) && allows g c (key c 0 p)

def sweep (gs : List Guard) (c : Chart) (xs : List P) : Nat → Bool
  | 0 => true
  | k+1 => if gs.all (fun g => holds g c xs) then sweep gs c (sparseStep xs) k else false

theorem swept {gs : List Guard} {c : Chart} {xs : List P} (s len : Nat)
    (h : sweep gs c (simulate xs s) len = true) {g : Guard} (hg : g ∈ gs) (r : Nat) (hr : r < len) :
    holds g c (simulate xs (s+r)) = true := by
  induction len generalizing s r with
  | zero => omega
  | succ n ih =>
    rw [sweep] at h
    split at h
    · next row =>
      cases r with
      | zero => exact List.all_eq_true.mp row g hg
      | succ r =>
        rw [show s+r.succ=s+1+r by omega]
        exact ih (s+1) h r (by omega)
    · contradiction

def Within (g : Guard) (n : Nat) (b : Board) :=
  ∀ p : P, b p.x p.y = true → proj g.h p ≤ g.bound + n*g.rate

theorem bound {w : Region.Spec} {xs : List P} (ok : Region.verify xs w = true)
    (zero : w.start = 0) {r : Nat} (hr : r < w.period)
    {g : Guard} (test : holds g w.c (simulate xs r) = true) (n : Nat) :
    Within g n (run (live xs) (r+n*w.period)) := by
  simp only [holds,List.all_eq_true,Bool.and_eq_true,decide_eq_true_eq] at test
  induction n with
  | zero =>
    intro p hp
    rw [Nat.zero_mul,Nat.add_zero,← simCorrect] at hp
    simpa using (test p ((live_spec _ _).mp hp)).1
  | succ n ih =>
    intro p hp
    let a := sub p (scale ((n:Int)+1) w.c.drift)
    rw [bodyForm ok zero hr,Int.natCast_succ] at hp
    have ha : allows g w.c (key w.c ((n:Int)+1) a) = true := by
      obtain ⟨k,hk,ek⟩ := List.any_eq_true.mp hp
      simp only [ph,zero,Nat.zero_add,learn,mem_distinct,List.mem_map] at hk
      obtain ⟨q,hq,rfl⟩ := hk
      rw [show key w.c ((n:Int)+1) a = key w.c 0 q from of_decide_eq_true ek]
      exact (test q hq).2
    obtain ⟨q,eq,le⟩ := decrease (Region.verified ok).chart g n a ha
    let z := add q (scale n w.c.drift)
    have hz : run (live xs) (r+n*w.period) z.x z.y = true := by
      rw [bodyForm ok zero hr,show sub z (scale n w.c.drift) = q by
        ext <;> simp [z,sub,add],← eq]
      exact hp
    have old := ih z hz
    have link : proj g.h p + proj g.h q = proj g.h z + proj g.h a + proj g.h w.c.drift := by
      simp only [a,z,proj,sub,add,scale]
      grind
    rw [Int.natCast_succ,Int.add_mul,Int.one_mul]
    omega

#print axioms Region.Mosaic.bound
end Region.Mosaic
