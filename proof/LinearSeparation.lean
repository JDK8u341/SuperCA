-- Relative to a moving source, a new batch has age zero. A finite
-- traveller in cycle n must be independent of every batch age j < n.
-- The same test compares a younger batch with an older one.
import Fleet
set_option autoImplicit false
set_option maxHeartbeats 2400000
namespace SuperCA.Linear
open Space Region Region.Layer Fleet

def axes : List P :=
  [⟨1,0⟩,⟨-1,0⟩,⟨0,1⟩,⟨0,-1⟩,⟨1,1⟩,⟨1,-1⟩,⟨-1,1⟩,⟨-1,-1⟩]

-- The difference is (p+v-q) + (n-1-j)v + j(v-w). If one of
-- the coefficients vanishes, use the exact ray decision procedure.
def misses (p v q w : P) : Bool :=
  if v == ⟨0,0⟩ then clear p v q w
  else if v == w then clear (add p v) v q ⟨0,0⟩
  else axes.any fun h =>
    decide (0 ≤ proj h v ∧ proj h w ≤ proj h v ∧
      proj h q + 2*one h < proj h p + proj h v)

theorem proj_add (h p v : P) (n : Nat) :
    proj h (add p (scale n v)) = proj h p + n*proj h v := by
  simp only [proj,add,scale]
  grind

theorem misses_safe {p v q w : P} (ok : misses p v q w = true) {n j : Nat} (hj : j < n)
    (z : P) (i a u b : Int) (hi : -1 ≤ i ∧ i ≤ 1) (ha : -1 ≤ a ∧ a ≤ 1)
    (hu : -1 ≤ u ∧ u ≤ 1) (hb : -1 ≤ b ∧ b ≤ 1)
    (first : add p (scale n v) = ⟨z.x+i,z.y+a⟩)
    (second : add q (scale j w) = ⟨z.x+u,z.y+b⟩) : False := by
  unfold misses at ok
  split at ok
  · next e =>
    rw [beq_iff_eq] at e
    have safe := clear_safe ok j
    apply safe
    rw [second]
    rw [e] at first ⊢
    simp only [P.ext_iff,add,scale,Int.mul_zero] at first ⊢
    omega
  split at ok
  · next e =>
    rw [beq_iff_eq] at e
    have safe := clear_safe ok (n-1-j)
    have eq : add (add p v) (scale (n-1-j:Nat) v) =
        sub (add p (scale n v)) (scale j v) := by
      have subscript : ((n-1-j:Nat):Int) = (n:Int)-1-j := by omega
      ext <;> simp only [add,sub,scale,subscript] <;> grind
    apply safe
    rw [eq,first]
    rw [← e] at second
    simp only [P.ext_iff,add,sub,scale,Int.mul_zero] at second ⊢
    omega
  · obtain ⟨h,_,r⟩ := List.any_eq_true.mp ok
    rw [decide_eq_true_eq] at r
    have low := Int.mul_le_mul_of_nonneg_left r.2.1 (Int.natCast_nonneg j)
    have high := Int.mul_le_mul_of_nonneg_right (show (j:Int)+1 ≤ n by omega) r.1
    rw [Int.add_mul,Int.one_mul] at high
    have left := (project_unit h z i a hi ha).2
    have right := (project_unit h z u b hu hb).1
    rw [← first,proj_add] at left
    rw [← second,proj_add] at right
    omega

def against (a b : Part) :=
  a.cells.all fun p => b.cells.all fun q => misses p a.delta q b.delta

def separated (as bs : List Part) := as.all fun a => bs.all (against a)

theorem pair {a b : Part} (ok : against a b = true) {n j : Nat} (hj : j < n) :
    Apart (part a n) (part b j) := by
  intro z
  by_cases free : EmptyAt (part a n) z
  · exact .inl free
  right
  intro u v hu hv
  cases h : part b j (z.x+u) (z.y+v) with
  | false => rfl
  | true =>
    exfalso
    apply free
    intro i k hi hk
    cases g : part a n (z.x+i) (z.y+k) with
    | false => rfl
    | true =>
      let p := sub ⟨z.x+i,z.y+k⟩ (scale n a.delta)
      let q := sub ⟨z.x+u,z.y+v⟩ (scale j b.delta)
      simp only [against,List.all_eq_true] at ok
      have yes := ok p ((live_spec _ p).mp g) q ((live_spec _ q).mp h)
      exact False.elim (misses_safe yes hj z i k u v hi hk hu hv
        (by ext <;> simp [p,sub,add]) (by ext <;> simp [q,sub,add]))

theorem mergeRight {a b c : Board} (h : Apart a b) (k : Apart a c) : Apart a (union b c) := by
  intro p
  rcases h p with e|e
  · exact .inl e
  rcases k p with f|f
  · exact .inl f
  right
  intro i j hi hj
  rw [union,e i j hi hj,f i j hi hj]
  rfl

theorem swap {a b : Board} (h : Apart a b) : Apart b a := fun p => (h p).symm

theorem noneRight (a : Board) : Apart a (fun _ _ => false) :=
  fun _ => .inr (by intro i j hi hj; rfl)

theorem across {as bs : List Part} (ok : separated as bs = true) {n j : Nat}
    (hj : j < n) : Apart (picture n as) (picture j bs) := by
  simp only [separated,List.all_eq_true] at ok
  induction as with
  | nil => exact swap (noneRight _)
  | cons a as ih =>
    rw [picture]
    apply swap
    apply mergeRight
    · apply swap
      have h := ok a (by simp)
      clear ok ih
      induction bs with
      | nil => exact noneRight _
      | cons b bs tail =>
        rw [picture]
        exact mergeRight (pair (h b (by simp)) hj) (tail (fun c hc => h _ (by simp [hc])))
    · exact swap (ih fun b hb => ok _ (by simp [hb]))

def copies (bs : List Part) : Nat → Board
  | 0 => fun _ _ => false
  | n+1 => union (picture n bs) (copies bs n)

theorem older {as bs : List Part} (ok : separated as bs = true)
    (n m : Nat) (le : m ≤ n) : Apart (picture n as) (copies bs m) := by
  induction m with
  | zero => exact noneRight _
  | succ m ih =>
    rw [copies]
    exact mergeRight (across ok (by omega)) (ih (by omega))

#print axioms SuperCA.Linear.misses_safe
#print axioms SuperCA.Linear.older
end SuperCA.Linear
