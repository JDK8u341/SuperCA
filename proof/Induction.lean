import Space
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Space

theorem smallBox (fact : finiteCheck = true) (x y : Int) (hx : x.natAbs ≤ 62) (hy : y.natAbs ≤ 62) :
    seed x y = shape 0 x y ∧ ∀ t : Nat, t < 68 → step (shape t) x y = shape (t+1) x y := by
  unfold finiteCheck at fact
  have h := List.all_eq_true.mp fact (x+62).toNat (List.mem_range.mpr (by omega))
  have h' := List.all_eq_true.mp h (y+62).toNat (List.mem_range.mpr (by omega))
  have xeq : ((x+62).toNat:Int)-62=x := by omega
  have yeq : ((y+62).toNat:Int)-62=y := by omega
  simp only [xeq,yeq,Bool.and_eq_true,beq_iff_eq] at h'
  exact ⟨h'.1,fun t ht => beq_iff_eq.mp
    (List.all_eq_true.mp h'.2 t (List.mem_range.mpr ht))⟩

theorem outside (t : Nat) (x y : Int) (ht : t ≤ 68)
    (h : 62 ≤ x.natAbs ∨ 62 ≤ y.natAbs) : shape t x y = false := by
  unfold shape depth dist
  dsimp only
  split
  · rw [ite_eq_right (by omega)]
  · rw [ite_eq_right (by omega), ite_eq_left (by omega)]

theorem start (ok : finiteCheck = true) : run seed 0 = shape 0 := by
  change seed = _
  funext x y
  by_cases h : x.natAbs ≤ 62 ∧ y.natAbs ≤ 62
  · exact (smallBox ok x y h.1 h.2).1
  · rw [outside 0 x y (by omega) (by omega)]
    unfold seed
    rw [ite_eq_right (by omega)]

theorem firstSteps (ok : finiteCheck = true) (t : Nat) (ht : t < 68) : step (shape t) = shape (t+1) := by
  funext x y
  by_cases h : x.natAbs ≤ 62 ∧ y.natAbs ≤ 62
  · exact (smallBox ok x y h.1 h.2).2 t ht
  · unfold step
    repeat rw [outside _ _ _ (by omega) (by omega)]
    rfl

-- Far from an axis, moving a coordinate two units inward preserves its
-- sign and parity, even at either neighbor.
def offset (x : Int) : Int :=
  if 15 ≤ x then -2 else if x ≤ -15 then 2 else 0

theorem farShift (x : Int) (h : 15 ≤ x.natAbs) (a : Int)
    (ha : -1 ≤ a ∧ a ≤ 1) :
    (x+offset x+a).natAbs + 2 = (x+a).natAbs ∧
    clip (x+offset x+a) = clip (x+a) ∧
    (x+offset x+a)%2 = (x+a)%2 := by
  unfold clip offset
  repeat' first | omega | split

theorem sameCell (t : Nat) (x y u v : Int) (ht : 64 ≤ t)
    (h : dist x y = dist u v + 2) (hx : clip x = clip u)
    (hy : clip y = clip v) (hp : x%2=u%2) :
    shape (t+4) x y = shape t u v := by
  have hd : depth (t+4) x y = depth t u v := by unfold depth; omega
  have hr : (t+4)%4=t%4 := by omega
  unfold shape
  have l : ¬ t+4 < 64 := by omega
  have r : ¬ t < 64 := by omega
  simp only [ite_eq_right l,ite_eq_right r,hd,hx,hy,hp,hr]

theorem stripe (t : Nat) (x y : Int) (ht : 64 ≤ t)
    (h : dist x y ≤ 2*((t/4:Nat):Int)) : shape t x y = (x%2 == 0) := by
  unfold shape
  rw [ite_eq_right (by omega)]
  exact ite_eq_left (by unfold depth; omega)

-- One translation works simultaneously for all nine input sites and
-- for the output site, at both t and t+1.
theorem localCopy (t : Nat) (x y : Int) (ht : 64 ≤ t) :
    ∃ u v : Int, ∀ s : Nat, t ≤ s → ∀ a b : Int, -1 ≤ a → a ≤ 1 → -1 ≤ b → b ≤ 1 →
      shape (s+4) (x+a) (y+b) = shape s (u+a) (v+b) := by
  by_cases h : 15 ≤ x.natAbs
  · refine ⟨x+offset x,y,?_⟩
    intro s hs a b al ar bl br
    obtain ⟨hd,hc,hp⟩ := farShift x h a ⟨al,ar⟩
    exact sameCell s _ _ _ _ (by omega) (by unfold dist; omega) hc.symm rfl hp.symm
  by_cases j : 15 ≤ y.natAbs
  · refine ⟨x,y+offset y,?_⟩
    intro s hs a b al ar bl br
    obtain ⟨hd,hc,_⟩ := farShift y j b ⟨bl,br⟩
    exact sameCell s _ _ _ _ (by omega) (by unfold dist; omega) rfl hc.symm rfl
  · refine ⟨x,y,?_⟩
    intro s hs a b al ar bl br
    rw [stripe (s+4) _ _ (by omega) (by unfold dist; omega),
        stripe s _ _ (by omega) (by unfold dist; omega)]

theorem advance (ok : finiteCheck = true) (t : Nat) : step (shape t) = shape (t+1) := by
  induction t using Nat.strongRecOn with
  | ind t ih =>
    by_cases early : t < 68
    · exact firstSteps ok t early
    let s := t-4
    have hs : 64 ≤ s := by omega
    have prev := ih s (by omega)
    have eqt : t = s+4 := by omega
    rw [eqt]
    funext x y
    obtain ⟨u,v,h⟩ := localCopy s x y hs
    have q (k : Nat) (hk : s ≤ k) (a b : Int)
        (ha : -1 ≤ a) (ha' : a ≤ 1) (hb : -1 ≤ b) (hb' : b ≤ 1) :=
      h k hk a b ha ha' hb hb'
    have h0 := q s (by omega)
    have hout := q (s+1) (by omega) 0 0 (by omega) (by omega) (by omega) (by omega)
    simp only [Int.add_zero] at hout
    rw [show s+4+1=s+1+4 by omega,hout,← prev]
    unfold step
    have hcell (a b : Int) (ha : -1 ≤ a ∧ a ≤ 1) (hb : -1 ≤ b ∧ b ≤ 1) :=
      h0 a b ha.1 ha.2 hb.1 hb.2
    have z : -1 ≤ (0:Int) ∧ (0:Int) ≤ 1 := by omega
    have p : -1 ≤ (1:Int) ∧ (1:Int) ≤ 1 := by omega
    have n : -1 ≤ (-1:Int) ∧ (-1:Int) ≤ 1 := by omega
    simp only [Int.sub_eq_add_neg,
      show shape (s+4) x y = shape s u v from by simpa using hcell 0 0 z z,
      show shape (s+4) x (y+ -1) = shape s u (v+ -1) from by simpa using hcell 0 (-1) z n,
      show shape (s+4) x (y+1) = shape s u (v+1) from by simpa using hcell 0 1 z p,
      show shape (s+4) (x+ -1) y = shape s (u+ -1) v from by simpa using hcell (-1) 0 n z,
      show shape (s+4) (x+1) y = shape s (u+1) v from by simpa using hcell 1 0 p z,
      hcell (-1) (-1) n n,hcell (-1) 1 n p,hcell 1 (-1) p n,hcell 1 1 p p]

theorem allTimesGiven (ok : finiteCheck = true) (t : Nat) : run seed t = shape t := by
  induction t with
  | zero => exact start ok
  | succ t ih => rw [run,ih,advance ok]

theorem allTimes (t : Nat) : run seed t = shape t := allTimesGiven checked t

end Space
