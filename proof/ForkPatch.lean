import Fork
set_option autoImplicit false
set_option maxHeartbeats 2100000
namespace Region.Fork
open Space Band Road

-- At the leading edge both copies use the right road. Their y coordinates
-- coincide after undoing their respective embeddings.
theorem fastFold {s : Scheme} (h : Good s) {k x : Int} (hk : 1 ≤ k)
    (hx : s.gap+k*s.a+(s.fast-s.a) ≤ x) (y : Int) :
    fold2 s.plan k x y = fold2 s.plan (k-1) (x-s.fast) y := by
  have ha := h.slow
  have hv := h.fast
  have left := h.left
  have right := h.right
  have pos := Int.mul_le_mul_of_nonneg_right hk (show 0 ≤ s.a by omega)
  rw [Int.one_mul] at pos
  have eq : s.plan.right.fold k x = s.plan.right.fold (k-1) (x-s.fast) := by
    exact high (tail := .last s.fast) hx (by simp only [fold,speed,Int.sub_mul,Int.one_mul]; omega) h.fast
  unfold fold2
  simp only [show s.plan.a = s.a from rfl,show s.plan.cut = s.cut from rfl,
    Int.sub_add_cancel,Int.mul_add,Int.mul_one,Int.mul_comm s.a k]
  rw [ite_eq_right (by omega : ¬ x < s.cut-2),ite_eq_right (by omega),
      ite_eq_right (by omega),ite_eq_right (by omega),eq]

theorem gapBounds {s : Scheme} (h : Good s) {k x : Int}
    (hx : s.gap+k*s.a+(s.fast-s.a) ≤ x) :
    4 ≤ width s (k-1) (x-s.fast) ∧
    width s k x = width s (k-1) (x-s.fast) + jump s := by
  have right := h.right
  have hv := h.fast
  have up := h.up
  have lo : 4 ≤ x-s.fast-s.hinge-(k-1)*s.a := by rw [Int.sub_mul,Int.one_mul]; omega
  simp only [width,jump,show max 0 (x-s.hinge-k*s.a) = x-s.hinge-k*s.a by omega,
    show max 0 (x-s.fast-s.hinge-(k-1)*s.a) = x-s.fast-s.hinge-(k-1)*s.a by omega]
  constructor
  · have eq := Int.mul_le_mul_of_nonneg_left lo (show 0 ≤ s.slope by omega)
    omega
  · grind

-- The offset is chosen for the whole neighbourhood. In the middle case
-- both windows are empty even when the gap grows by more than one tile.
theorem wedge (Y J j : Int) (hj : 0 < J) :
    ∃ b : Int, ∀ w y : Int, 4 ≤ w → Near j y →
      down Y (w+J) y = down Y w (y-b) := by
  by_cases lo : j ≤ Y
  · refine ⟨0,?_⟩
    intro w y hw hy
    unfold Near at hy
    simp only [Int.sub_zero,down]
    split
    · rfl
    · rw [ite_eq_right (by omega),ite_eq_right (by omega)]
  by_cases hi : Y+J < j
  · refine ⟨J,?_⟩
    intro w y hw hy
    unfold Near at hy
    unfold down
    rw [ite_eq_right (by omega : ¬ y < Y),ite_eq_right (by omega : ¬ y-J < Y)]
    simp only [show y-J-w = y-(w+J) by omega,show Y+w ≤ y-J ↔ Y+(w+J) ≤ y by omega]
  · refine ⟨j-(Y+1),?_⟩
    intro w y hw hy
    unfold Near at hy
    unfold down
    rw [ite_eq_right (by omega),ite_eq_right (by omega),ite_eq_right (by omega),
      ite_eq_right (by omega)]

theorem pull {s : Scheme} (h : Good s) {n : Int} (hn : 1 ≤ n) (i j : Int) :
    ∃ a b : Int, ∀ x y : Int, Near i x → Near j y → ∀ k : Int, Age 1 n k →
      address s k x y = address s (k-1) (x-a) (y-b) := by
  have ha := h.slow
  have hf := h.fast
  by_cases lo : i < s.cut+s.a-1
  · obtain ⟨b,t⟩ := back h hn lo j
    exact ⟨0,b,by simpa only [Int.sub_zero] using t⟩
  by_cases mid : i+1 < s.gap+(s.a+2)+n*s.fast
  · refine ⟨s.a,0,?_⟩
    intro x y hx _ k hk
    unfold Near at hx
    unfold Age at hk
    have le := Int.mul_le_mul_of_nonneg_right hk.1 (show 0 ≤ s.fast by omega)
    rw [Int.sub_zero]
    exact slowAddress h (by omega) (by omega) _
  · have hj : 0 < jump s := Int.mul_pos h.up (by omega)
    obtain ⟨b,bshift⟩ := wedge s.split (jump s) j hj
    refine ⟨s.fast,b,?_⟩
    intro x y hx hy k hk
    unfold Near at hx
    unfold Age at hk
    have le := Int.mul_le_mul_of_nonneg_right hk.2 (show 0 ≤ s.a by omega)
    rw [Int.add_mul,Int.one_mul] at le
    have ge := Int.mul_le_mul_of_nonneg_right hn (show 0 ≤ s.fast-s.a by omega)
    rw [Int.one_mul,Int.mul_sub] at ge
    have bound : s.gap+k*s.a+(s.fast-s.a) ≤ x := by omega
    obtain ⟨w,eq⟩ := gapBounds h bound
    rw [address,address,eq,bshift _ _ w hy]
    exact congrArg (fun f => Option.map f _) (funext (fastFold h (by omega) bound))

def embed (s : Scheme) (k : Int) (p : P) : P :=
  let (x,y) := s.grid.tile p
  s.grid.slide p 0 (up s.split (width s k x) y-y)

def flatten (s : Scheme) (k : Int) (p : P) : Option P :=
  let (x,y) := s.grid.tile p
  (down s.split (width s k x) y).map (fun z => s.grid.slide p 0 (z-y))

def refPoint (s : Scheme) (k : Int) (p : P) : Option P :=
  let (x,y) := s.grid.tile p
  (address s k x y).map fun z => embed s 0 (s.grid.slide p (z.1-x) (z.2-y))

theorem ref_eq {s : Scheme} (h : Good s) (k : Int) (p : P) :
    refPoint s k p = (flatten s k p).map (fun q => embed s 0 (basePoint s.flat k q)) := by
  simp only [refPoint,address,flatten]
  cases down s.split (width s k (s.grid.tile p).1) (s.grid.tile p).2 with
  | none => rfl
  | some y =>
    simp only [Option.map_some,basePoint,Scheme.flat,slide_tile h.grid,
      Int.add_zero,show (s.grid.tile p).2+(y-(s.grid.tile p).2)=y by omega,slide_add,Int.zero_add]
    congr 3
    omega

theorem patch {s : Scheme} (hs : s.ok = true) {n : Int} (hn : 1 ≤ n) (p : P) :
    ∃ q : P, ∀ e : P, -1 ≤ e.x ∧ e.x ≤ 1 → -1 ≤ e.y ∧ e.y ≤ 1 →
      ∀ k : Int, Age 1 n k →
        refPoint s k (add p e) = refPoint s (k-1) (add q e) := by
  have h := good hs
  obtain ⟨a,b,shift⟩ := pull h hn (s.grid.tile p).1 (s.grid.tile p).2
  refine ⟨s.grid.slide p (-a) (-b),?_⟩
  intro e hx hy k hk
  obtain ⟨u,v⟩ := near_tile h.grid p e hx hy
  have mv : add (s.grid.slide p (-a) (-b)) e = s.grid.slide (add p e) (-a) (-b) := by
    simp only [slide_xy]
    ext <;> simp only [add] <;> omega
  rw [mv]
  simp only [refPoint,slide_tile h.grid,← Int.sub_eq_add_neg,shift _ _ u v k hk]
  refine congrArg (fun f => Option.map f _) (funext ?_)
  intro z
  rw [slide_add]
  congr 2 <;> omega

def readPoint (b : Board) : Option P → Bool
  | none => false
  | some q => b q.x q.y

def draw (s : Scheme) (b : Board) (n : Nat) : Board :=
  fun x y => readPoint b (refPoint s n ⟨x,y⟩)

def picture (s : Scheme) (period : Nat) (f : Nat → Board) (t : Nat) : Board :=
  fun x y => readPoint (f (t%period)) (refPoint s (t/period : Nat) ⟨x,y⟩)

theorem transition {m : Scheme} (hm : m.ok = true) {period : Nat} (hp : 0 < period)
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

theorem induction_all {m : Scheme} (hm : m.ok = true) {period : Nat} (hp : 0 < period)
    {f : Nat → Board} (early : ∀ r : Nat, r < period →
      step (picture m period f r) = picture m period f (r+1)) (s : Nat) :
    step (picture m period f s) = picture m period f (s+1) := by
  induction s using Nat.strongRecOn with
  | ind s ih =>
    by_cases small : s < period
    · exact early s small
    · have h := transition hm hp f (s-period) (ih _ (by omega))
      rwa [Nat.sub_add_cancel (by omega)] at h

#print axioms Region.Fork.induction_all
end Region.Fork
