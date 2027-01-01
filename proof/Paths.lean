-- Each moving cell follows a ray on the lattice. After a finite lead,
-- the clipped coordinates are fixed on each residue and the unclipped
-- band index is affine. Decide whether it ever meets an occupied key.
import Support
set_option autoImplicit false
set_option maxHeartbeats 1950000
namespace Region.Layer

structure Path where
  low : P
  high : P
  stride : Nat
  axes : P
  lead : Nat
  contact : Bool
  deriving Inhabited, Repr

def Path.ok (s : Path) (c : Chart) (v : P) : Bool :=
  decide (0 < s.stride ∧ scale s.stride (sub v c.drift) =
    add (scale s.axes.x c.u) (scale s.axes.y c.v))

def locked (h i a : Int) : Bool :=
  decide (a = 0 ∨ (0 < a ∧ h ≤ i) ∨ (a < 0 ∧ i ≤ -1-h))

theorem lock {h i a : Int} (hi : 0 ≤ h) (e : locked h i a = true) (k : Int) (hk : 0 ≤ k) :
    cap h (i+k*a) = cap h i ∧ idx (i+k*a) = idx i + k*a.natAbs := by
  rw [locked,decide_eq_true_eq] at e
  unfold cap idx
  rcases e with rfl|⟨pos,low⟩|⟨neg,high⟩
  · simp
  · have := Int.mul_nonneg hk (Int.le_of_lt pos)
    rw [show (a.natAbs : Int) = a by omega]
    repeat' first | omega | split
  · have := Int.mul_nonpos_of_nonneg_of_nonpos hk (Int.le_of_lt neg)
    rw [show (a.natAbs : Int) = -a by omega,Int.mul_neg]
    repeat' first | omega | split

def hits (b slope target : Int) : Bool :=
  if target = 0 then decide (b ≤ 0 ∨ slope < 0)
  else
    let z := if slope = 0 then 0 else (target-b)/slope
    decide (0 ≤ z ∧ b+z*slope = target)

theorem hits_of_eq {b slope target : Int} {k : Int} (hk : 0 ≤ k)
    (e : max 0 (b+k*slope) = target) : hits b slope target = true := by
  unfold hits
  split
  next zero =>
    rw [decide_eq_true_eq]
    by_cases pos : 0 ≤ slope
    · have := Int.mul_nonneg hk pos
      omega
    · omega
  next nz =>
    dsimp only
    rw [decide_eq_true_eq]
    have eq : b+k*slope = target := by omega
    split
    next z => simp [z] at eq ⊢; exact eq
    next ne =>
      rw [show target-b=k*slope by omega,Int.mul_ediv_cancel _ ne]
      exact ⟨hk,eq⟩

def loc (c : Chart) (v q : P) (n : Nat) : P :=
  add q (scale n (sub v c.drift))
def bandIndex (c : Chart) (p : P) (n : Nat) : Int :=
  idx (ix c p)+idx (iy c p)-n-c.pad
def slope (s : Path) := one s.axes - s.stride

theorem pathKey {s : Path} {c : Chart} {v : P} (hc : valid c = true)
    (hs : s.ok c v = true) (q : P) (r : Nat)
    (hx : locked c.hx (ix c (loc c v q r)) s.axes.x = true)
    (hy : locked c.hy (iy c (loc c v q r)) s.axes.y = true) (k : Nat) :
    let z := loc c v q r
    key c (r+k*s.stride : Nat) (loc c v q (r+k*s.stride)) =
      ⟨(key c r z).base,max 0 (bandIndex c z r + k*slope s)⟩ := by
  rw [Path.ok,decide_eq_true_eq] at hs
  obtain ⟨ux,uy,_⟩ := conditions hc
  obtain ⟨ex,lx⟩ := lock ux hx k (Int.natCast_nonneg _)
  obtain ⟨ey,ly⟩ := lock uy hy k (Int.natCast_nonneg _)
  have step : loc c v q (r+k*s.stride) = move c (loc c v q r) (k*s.axes.x) (k*s.axes.y) := by
    have e := hs.2
    simp only [P.ext_iff,add,sub,scale] at e
    ext <;> simp only [loc,add,sub,move,scale,Int.natCast_add,Int.natCast_mul] <;> grind
  simp only [step,key,move_ix hc,move_iy hc,ex,ey,lx,ly,move_add,Int.natCast_add,Int.natCast_mul]
  congr 1
  · congr 1 <;> omega
  · unfold bandIndex slope one
    congr 1
    grind

def clearClass (s : Path) (c : Chart) (v q : P) (ks : List Key) (r : Nat) : Bool :=
  let p := loc c v q r
  locked c.hx (ix c p) s.axes.x && locked c.hy (iy c p) s.axes.y &&
   ks.all fun a => a.base != (key c r p).base || !hits (bandIndex c p r) (slope s) a.band

theorem classFree {s : Path} {c : Chart} {v q : P} {ks : List Key} {r : Nat}
    (hc : valid c = true) (hs : s.ok c v = true)
    (e : clearClass s c v q ks r = true) (k : Nat) :
    key c (r+k*s.stride : Nat) (loc c v q (r+k*s.stride)) ∉ ks := by
  simp only [clearClass,Bool.and_eq_true,List.all_eq_true] at e
  intro h
  have z := e.2 _ h
  rw [pathKey hc hs q r e.1.1 e.1.2 k] at z
  simp only [bne_self_eq_false,Bool.false_or] at z
  have good := hits_of_eq (b := bandIndex c (loc c v q r) r) (slope := slope s)
    (Int.natCast_nonneg k) rfl
  simp [good] at z

def clearPath (s : Path) (c : Chart) (v q : P) (ks : List Key) : Bool :=
  ((List.range s.lead).all fun r => !ks.contains (key c r (loc c v q r))) &&
  ((List.range s.stride).all fun r => clearClass s c v q ks (s.lead+r))

theorem pathFree {s : Path} {c : Chart} {v q : P} {ks : List Key}
    (hc : valid c = true) (hs : s.ok c v = true) (ok : clearPath s c v q ks = true)
    (n : Nat) : key c n (loc c v q n) ∉ ks := by
  simp only [clearPath,Bool.and_eq_true,List.all_eq_true,List.mem_range] at ok
  by_cases low : n < s.lead
  · have no := ok.1 n low
    simpa using no
  have hp : 0 < s.stride := (of_decide_eq_true hs).1
  have h := classFree hc hs (ok.2 ((n-s.lead)%s.stride) (Nat.mod_lt _ hp)) ((n-s.lead)/s.stride)
  rw [Nat.add_assoc,Nat.mul_comm ((n-s.lead)/s.stride),Nat.mod_add_div,
    Nat.add_sub_of_le (by omega : s.lead ≤ n)] at h
  exact h

#print axioms Region.Layer.pathFree
end Region.Layer
