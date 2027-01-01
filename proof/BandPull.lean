import Road
set_option autoImplicit false
set_option maxHeartbeats 1800000
namespace Region.Band
open Road

structure Plan where
  a : Int
  cut : Int
  left : Road
  right : Road
  vert : Road
  deriving Inhabited, Repr

def leftOK (cut : Int) : Road → Bool
  | last v => decide (v = 0)
  | gap v c e (last w) =>
    decide (v < 0 ∧ w = 0 ∧ e = 2 ∧ c - v + 2 ≤ cut-2)
  | _ => false

def valid (f : Plan) : Bool :=
  decide (2 ≤ f.a ∧ f.right.speed = f.a) && starts (f.cut+f.a) f.right &&
  leftOK f.cut f.left && ok 1 f.right && ok 2 f.vert

theorem facts {f : Plan} (hf : valid f = true) :
    2 ≤ f.a ∧ f.right.speed = f.a ∧ starts (f.cut+f.a) f.right = true ∧
    leftOK f.cut f.left = true ∧ ok 1 f.right = true ∧ ok 2 f.vert = true := by
  simp only [valid,Bool.and_eq_true,decide_eq_true_eq] at hf
  exact ⟨hf.1.1.1.1.1,hf.1.1.1.1.2,hf.1.1.1.2,hf.1.1.2,hf.1.2,hf.2⟩

-- In the middle, m labels the slab that generated this column. Age is
-- n-m. The overlap consists of the last two columns of slab m = -1.
def fold2 (f : Plan) (n i j : Int) : Int × Int :=
  if i < f.cut-2 then (f.left.fold n i, f.vert.fold n j)
  else if i < f.cut+f.a*(n+1) then
    let m := (i-f.cut)/f.a
    (i-m*f.a, f.vert.fold (n-m) j)
  else (f.right.fold n i,j)

theorem leftPull {cut : Int} {r : Road} (h : leftOK cut r = true) (i : Int) :
    ∃ a : Int, ∀ z : Int, Near i z → ∀ k : Int, 1 ≤ k →
      (if z < cut-2 then z-a < cut-2 ∧ r.fold k z = r.fold (k-1) (z-a)
       else a = 0) := by
  cases r with
  | last v =>
    have e : v = 0 := of_decide_eq_true h
    exact ⟨0,by simp [fold,e]⟩
  | gap v c e tail =>
    cases tail with
    | gap => contradiction
    | last w =>
      simp only [leftOK,decide_eq_true_eq] at h
      obtain ⟨hv,rfl,rfl,hc⟩ := h
      by_cases lo : i+1 < c+2
      · refine ⟨v,?_⟩
        intro z hz k _
        unfold Near at hz
        rw [ite_eq_left (by omega)]
        refine ⟨by omega,low hv ?_⟩
        simp only [speed,Int.mul_zero]
        omega
      · refine ⟨0,?_⟩
        intro z hz k hk
        unfold Near at hz
        split
        · refine ⟨by omega,?_⟩
          have bound := Int.mul_nonpos_of_nonneg_of_nonpos
            (show 0 ≤ k-1 by omega) (show v ≤ 0 by omega)
          rw [Int.sub_mul,Int.one_mul] at bound
          exact high (by simp only [speed]; omega) (by simp [fold,speed]) hv
        · rfl

theorem nearCut {f : Plan} (hf : valid f = true) {i : Int}
    (h : f.cut-2 ≤ i) (u : i < f.cut+f.a) :
    -1 ≤ (i-f.cut)/f.a ∧ (i-f.cut)/f.a ≤ 0 := by
  have ha := (facts hf).1
  rw [Int.le_ediv_iff_mul_le (by omega),Int.ediv_le_iff_le_mul (by omega)]
  simp only [Int.neg_mul,Int.one_mul,Int.zero_mul]
  omega

theorem backPart {f : Plan} (hf : valid f = true) {n : Int} (hn : 1 ≤ n)
    (i j : Int) (hi : i < f.cut+f.a-1) :
    ∃ a b : Int, ∀ x y : Int, Near i x → Near j y → ∀ k : Int, Age 1 n k →
      fold2 f k x y = fold2 f (k-1) (x-a) (y-b) := by
  obtain ⟨ha,_,_,hl,_,hy⟩ := facts hf
  obtain ⟨a,ax⟩ := leftPull hl i
  obtain ⟨b,byy⟩ := overlap f.vert hy n j hn
  refine ⟨a,b,?_⟩
  intro x y hx yy k hk
  unfold Age at hk
  have h := ax x hx k (by omega)
  unfold Near at hx
  unfold fold2
  split at h
  · next ex =>
      rw [ite_eq_left ex,ite_eq_left h.1,h.2,
        (byy y yy k (by unfold Age; omega)).1]
  · next ex =>
      subst a
      have low1 := Int.mul_le_mul_of_nonneg_left (show 1 ≤ k by omega) (show 0 ≤ f.a by omega)
      have low2 := Int.mul_le_mul_of_nonneg_left (show 1 ≤ k+1 by omega) (show 0 ≤ f.a by omega)
      rw [Int.mul_one] at low1 low2
      have m := nearCut hf (i := x) (by omega) (by omega)
      rw [Int.sub_zero,ite_eq_right ex,ite_eq_right ex,ite_eq_left (by omega),
        ite_eq_left (by rw [Int.sub_add_cancel]; omega)]
      dsimp only
      rw [(byy y yy (k-(x-f.cut)/f.a) (by unfold Age; omega)).1,
        show k-(x-f.cut)/f.a-1 = k-1-(x-f.cut)/f.a by omega]

theorem frontPart {f : Plan} (hf : valid f = true) {n : Int} (hn : 1 ≤ n)
    (i j : Int) (hi : f.cut+f.a-1 ≤ i) :
    ∃ a b : Int, ∀ x y : Int, Near i x → Near j y → ∀ k : Int, Age 1 n k →
      fold2 f k x y = fold2 f (k-1) (x-a) (y-b) := by
  obtain ⟨ha,hs,first,_,hr,_⟩ := facts hf
  obtain ⟨a,ax⟩ := overlap f.right hr n i hn
  refine ⟨a,0,?_⟩
  intro x y hx _ k hk
  have ⟨eq,h⟩ := ax x hx k hk
  have pos : 1 ≤ k := by unfold Age at hk; omega
  have width := Int.mul_nonneg (by omega : 0 ≤ f.a) (by omega : 0 ≤ k)
  have bound : f.cut+f.a+k*f.right.speed = f.cut+f.a*(k+1) := by rw [hs]; grind
  have bound' : f.cut+f.a+(k-1)*f.right.speed = f.cut+f.a*k := by rw [hs]; grind
  unfold Near at hx
  rw [Int.sub_zero]
  have out : f.cut+f.a*(k+1) ≤ x ↔ f.cut+f.a*k ≤ x-a := by
    rcases h with rfl|rest
    · rw [Int.mul_add,Int.mul_one]; omega
    · have := rest _ first
      omega
  have right : f.cut-2 ≤ x-a := by
    rcases h with rfl|rest
    · omega
    · have := rest _ first
      omega
  unfold fold2
  rw [ite_eq_right (by omega : ¬x < f.cut-2),ite_eq_right (by omega : ¬x-a < f.cut-2),
      Int.sub_add_cancel]
  by_cases large : f.cut+f.a*(k+1) ≤ x
  · rw [ite_eq_right (by omega),ite_eq_right (by omega),eq]
  · have ea : a = f.a := by
      rcases h with rfl|rest
      · assumption
      · have := rest _ first
        omega
    subst a
    rw [ite_eq_left (by omega),ite_eq_left (by omega)]
    dsimp only
    have div : (x-f.a-f.cut)/f.a = (x-f.cut)/f.a - 1 := by
      rw [show x-f.a-f.cut = x-f.cut+(-1)*f.a by grind,
        Int.add_mul_ediv_right _ _ (by omega)]
      omega
    rw [div,Int.sub_mul,Int.one_mul]
    congr 1
    · omega
    · congr 1; omega

theorem pullPlan {f : Plan} (hf : valid f = true) {n : Int} (hn : 1 ≤ n) (i j : Int) :
    ∃ a b : Int, ∀ x y : Int, Near i x → Near j y → ∀ k : Int, Age 1 n k →
      fold2 f k x y = fold2 f (k-1) (x-a) (y-b) := by
  by_cases hi : i < f.cut+f.a-1
  · exact backPart hf hn i j hi
  · exact frontPart hf hn i j (by omega)

#print axioms Region.Band.pullPlan
end Region.Band
