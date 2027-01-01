import Regions
set_option autoImplicit false
set_option maxHeartbeats 1800000
namespace Region
open Space

-- At *any* zoom m, all sufficiently late live cells in a single chart
-- lie on equally spaced three-term progressions in just five directions.
def velocities (c : Chart) : List P :=
  [c.drift, add c.drift c.u, sub c.drift c.u, add c.drift c.v, sub c.drift c.v]

private theorem trackAxis (h i m : Int) (hh : 0 ≤ h) (hm : 0 ≤ m) (hi : h+m ≤ idx i) :
    ∃ a : Int, (a = -1 ∨ a = 1) ∧ ∀ k : Int, -m ≤ k → k ≤ m →
      cap h (i+k*a) = cap h i ∧ idx (i+k*a) = idx i+k := by
  by_cases e : i < 0
  · refine ⟨-1,Or.inl rfl,?_⟩
    intro k hk _
    simp only [Int.mul_neg,Int.mul_one]
    unfold idx at hi
    unfold cap idx
    repeat' first | omega | split at *
  · refine ⟨1,Or.inr rfl,?_⟩
    intro k hk _
    simp only [Int.mul_one]
    unfold idx at hi
    unfold cap idx
    repeat' first | omega | split at *

theorem trackKey {c : Chart} (hc : valid c = true) (q : P) (n m : Int)
    (hm : 0 < m) (hn : 3*m ≤ n) :
    ∃ v ∈ velocities c, ∀ k : Int, -m ≤ k → k ≤ m →
      key c (n+k) (sub (add q (scale k v)) (scale (n+k) c.drift)) =
      key c n (sub q (scale n c.drift)) := by
  let z := sub q (scale n c.drift)
  obtain ⟨hx,hy,_⟩ := conditions hc
  have form (a b k : Int) :
      sub (add q (scale k (move c c.drift a b))) (scale (n+k) c.drift) =
      move c z (k*a) (k*b) := by
    ext <;> simp only [move,sub,add,scale,z] <;> grind
  by_cases lx : c.hx+m ≤ idx (ix c z)
  · obtain ⟨a,ha,act⟩ := trackAxis _ _ _ hx (by omega) lx
    refine ⟨move c c.drift a 0,?_,?_⟩
    · rcases ha with rfl|rfl
      · have e : move c c.drift (-1) 0 = sub c.drift c.u := by
          ext <;> simp [move,scale,sub,add] <;> omega
        simp [e,velocities]
      · have e : move c c.drift 1 0 = add c.drift c.u := by ext <;> simp [move,scale,add]
        simp [e,velocities]
    intro k hl hu
    obtain ⟨eq,up⟩ := act k hl hu
    rw [form]
    change _ = key c n z
    simp only [key,move_ix hc,move_iy hc,Int.mul_zero,Int.add_zero,eq,up,move_add,Int.zero_add]
    congr 1
    · congr 1; omega
    · omega
  by_cases ly : c.hy+m ≤ idx (iy c z)
  · obtain ⟨b,hb,act⟩ := trackAxis _ _ _ hy (by omega) ly
    refine ⟨move c c.drift 0 b,?_,?_⟩
    · rcases hb with rfl|rfl
      · have e : move c c.drift 0 (-1) = sub c.drift c.v := by
          ext <;> simp [move,scale,sub,add] <;> omega
        simp [e,velocities]
      · have e : move c c.drift 0 1 = add c.drift c.v := by ext <;> simp [move,scale,add]
        simp [e,velocities]
    intro k hl hu
    obtain ⟨eq,up⟩ := act k hl hu
    rw [form]
    change _ = key c n z
    simp only [key,move_ix hc,move_iy hc,Int.mul_zero,Int.add_zero,eq,up,move_add,Int.zero_add]
    congr 1
    · congr 1; omega
    · omega
  · refine ⟨c.drift,by simp [velocities],?_⟩
    intro k hl hu
    have e : sub (add q (scale k c.drift)) (scale (n+k) c.drift) = z := by
      ext <;> simp only [z,sub,add,scale] <;> grind
    rw [e]
    change _ = key c n z
    simp only [key,Chart.pad]
    congr 1
    omega

def HasChart (b : Board) : Prop :=
  ∃ (c : Chart) (period start : Nat) (f : Table), valid c = true ∧ 0 < period ∧
    ∀ s : Nat, run b (start+s) = frame c period f s

abbrev onCell (b : Board) (p : P) := b p.x p.y = true

theorem tracks {b : Board} (h : HasChart b) (m : Nat) (hm : 0 < m) :
    ∃ (p T : Nat) (dirs : List P), 0 < p ∧ dirs.length = 5 ∧
    ∀ t : Nat, T ≤ t → ∀ q : P, onCell (run b (t+m*p)) q →
      ∃ v ∈ dirs, onCell (run b t) (sub q (scale m v)) ∧
        onCell (run b (t+m*p+m*p)) (add q (scale m v)) := by
  obtain ⟨c,p,s,f,hc,hp,hf⟩ := h
  refine ⟨p,s+(2*m)*p,velocities c,hp,rfl,?_⟩
  intro t ht q mid
  obtain ⟨a,rfl⟩ := Nat.exists_eq_add_of_le (show s ≤ t by omega)
  have big : 2*m ≤ a/p := (Nat.le_div_iff_mul_le hp).mpr (by omega)
  obtain ⟨v,hv,act⟩ := trackKey hc q ((a/p : Nat) + (m:Int)) m (by omega) (by omega)
  refine ⟨v,hv,?_⟩
  simp only [onCell,Nat.add_assoc s,hf,frame,worldKey,relative,
    Nat.add_mul_mod_self_right,Nat.add_mul_div_right _ _ hp,Int.natCast_add,
    show (⟨q.x,q.y⟩ : P) = q from rfl] at mid ⊢
  have back := act (-m) (by omega) (by omega)
  have fwd := act m (by omega) (by omega)
  have e : add q (scale (-(m:Int)) v) = sub q (scale m v) := by
    ext <;> simp only [add,sub,scale] <;> grind
  rw [e,show ((a/p : Nat) : Int) + m + -(m:Int) = ((a/p : Nat) : Int) by omega] at back
  exact ⟨(congrArg (f (a%p)) back).trans mid, (congrArg (f (a%p)) fwd).trans mid⟩

#print axioms Region.tracks
end Region
