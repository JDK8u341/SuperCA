-- A finite decision procedure for all times along arbitrary affine rays.
-- The positive proof in Trace uses only one implication. The converse is
-- useful for distinguishing an inadequate leading segment from a real hit.
import Trace
set_option autoImplicit false
set_option maxHeartbeats 1800000
namespace Region.Layer
open Space

theorem hits_iff {b m a : Int} (ha : 0 ≤ a) :
    hits b m a = true ↔ ∃ k : Nat, max 0 (b+k*m) = a := by
  refine ⟨?_,fun ⟨k,e⟩ => hits_of_eq (Int.natCast_nonneg k) e⟩
  unfold hits
  split
  next zero =>
    simp only [decide_eq_true_eq]
    rintro (h|h)
    · exact ⟨0,by simp; omega⟩
    · have less := Int.mul_le_mul_of_nonneg_left (show m ≤ -1 by omega)
        (Int.natCast_nonneg b.toNat)
      rw [Int.mul_neg_one] at less
      exact ⟨b.toNat,by omega⟩
  next _ =>
    dsimp only
    rw [decide_eq_true_eq]
    generalize (if m = 0 then 0 else (a-b)/m) = k
    rintro ⟨pos,eq⟩
    exact ⟨k.toNat,by rw [Int.toNat_of_nonneg pos,eq]; omega⟩

theorem meet_iff (q v p d : P) :
    meet q v p d = true ↔ ∃ n : Nat, sub (add q (scale n v)) (scale n d) = p := by
  refine ⟨?_,fun ⟨_,e⟩ => met e⟩
  unfold meet
  dsimp only
  rw [decide_eq_true_eq]
  generalize (if (sub v d).x ≠ 0 then (sub p q).x / (sub v d).x else
    if (sub v d).y ≠ 0 then (sub p q).y / (sub v d).y else 0) = i
  rintro ⟨hi,h⟩
  refine ⟨i.toNat,?_⟩
  rw [Int.toNat_of_nonneg hi]
  simp only [P.ext_iff,add,sub,scale] at h ⊢
  grind

def Locked (s : Path) (c : Chart) (v q : P) (r : Nat) : Prop :=
  locked c.hx (ix c (loc c v q r)) s.axes.x = true ∧
  locked c.hy (iy c (loc c v q r)) s.axes.y = true

def Ready (s : Path) (c : Chart) (v q : P) : Prop :=
  ∀ i : Nat, i < s.stride → Locked s c v q (s.lead+i)

theorem clear_iff {s : Path} {c : Chart} {v q : P} {ks : List Key}
    (hc : valid c = true) (hs : s.ok c v = true) (nonneg : ∀ a ∈ ks, 0 ≤ a.band) :
    clearPath s c v q ks = true ↔
      Ready s c v q ∧ ∀ n : Nat, key c n (loc c v q n) ∉ ks := by
  constructor
  · intro yes
    refine ⟨?_,pathFree hc hs yes⟩
    simp only [clearPath,Bool.and_eq_true,List.all_eq_true,List.mem_range] at yes
    intro i hi
    have u := yes.2 i hi
    simp only [clearClass,Bool.and_eq_true] at u
    exact u.1
  rintro ⟨ready,free⟩
  simp only [clearPath,Bool.and_eq_true,List.all_eq_true,List.mem_range]
  refine ⟨fun r _ => by simpa using free r,?_⟩
  intro r hr
  have lock := ready r hr
  simp only [clearClass,Bool.and_eq_true,List.all_eq_true]
  refine ⟨lock,fun a ha => ?_⟩
  rw [Bool.or_eq_true]
  by_cases eq : a.base = (key c (s.lead+r : Nat) (loc c v q (s.lead+r))).base
  · right
    simp only [Bool.not_eq_true',Bool.eq_false_iff]
    intro hit
    obtain ⟨k,hk⟩ := (hits_iff (nonneg a ha)).mp hit
    apply free (s.lead+r+k*s.stride)
    rw [pathKey hc hs q _ lock.1 lock.2 k]
    rw [← eq,hk]
    exact ha
  · left; simpa using eq

def delayAt (d h b : Int) := (h*d+b.natAbs+1).toNat

theorem readyAt {d h b a : Int} (hd : 0 < d) {n : Nat} (hn : delayAt d h b ≤ n) :
    locked h ((b+n*a)/d) a = true := by
  rw [locked,decide_eq_true_eq]
  unfold delayAt at hn
  by_cases z : a = 0
  · exact .inl z
  by_cases pos : 0 < a
  · refine .inr (.inl ⟨pos,?_⟩)
    rw [Int.le_ediv_iff_mul_le hd]
    have lo := Int.mul_le_mul_of_nonneg_left (show 1 ≤ a from pos) (Int.natCast_nonneg n)
    rw [Int.mul_one] at lo
    omega
  · refine .inr (.inr ⟨by omega,?_⟩)
    have hi := Int.mul_le_mul_of_nonneg_left (show a ≤ -1 by omega) (Int.natCast_nonneg n)
    rw [Int.mul_neg_one] at hi
    have lo := Int.ediv_mul_le (b+n*a) (by omega : d ≠ 0)
    apply Classical.byContradiction
    intro bad
    have ge : -h ≤ (b+n*a)/d := by omega
    have large := Int.mul_le_mul_of_nonneg_right ge (Int.le_of_lt hd)
    rw [Int.neg_mul] at large
    omega

def limitAt (c : Chart) (q : P) :=
  max (delayAt c.d c.hx (det (sub q c.origin) c.v))
      (delayAt c.d c.hy (det c.u (sub q c.origin)))

def waitFor (c : Chart) : List P → Nat
  | [] => 0
  | q::qs => max (limitAt c q) (waitFor c qs)

theorem waitEnough {qs : List P} {q : P} (h : q ∈ qs) (c : Chart) :
    limitAt c q ≤ waitFor c qs := by
  induction qs with
  | nil => contradiction
  | cons x xs ih =>
    rw [waitFor]
    rcases List.mem_cons.mp h with rfl|mem
    · exact Nat.le_max_left _ _
    · exact Nat.le_trans (ih mem) (Nat.le_max_right _ _)

-- Cramer's rule always supplies a stride. No bound on the amount of work
-- is needed here. The fast, bounded prover can select a smaller one by gcd.
def derive (c : Chart) (v lo hi : P) (qs : List P) : Path :=
  ⟨lo,hi,c.d.toNat,⟨det (sub v c.drift) c.v,det c.u (sub v c.drift)⟩,waitFor c qs,false⟩

theorem derive_ok {c : Chart} (hc : valid c = true) (v lo hi : P) (qs : List P) :
    (derive c v lo hi qs).ok c v = true := by
  have hd := (conditions hc).2.2.1
  simp only [Path.ok,derive,Int.toNat_of_nonneg (Int.le_of_lt hd),decide_eq_true_eq]
  refine ⟨by omega,?_⟩
  ext <;> simp only [scale,add,Chart.d,det] <;> grind

theorem derive_ready {c : Chart} (hc : valid c = true) (v lo hi : P)
    {qs : List P} {q : P} (hq : q ∈ qs) : Ready (derive c v lo hi qs) c v q := by
  have hd := (conditions hc).2.2.1
  intro r _
  let n := waitFor c qs+r
  have hx : ix c (loc c v q n) =
      (det (sub q c.origin) c.v + n*det (sub v c.drift) c.v)/c.d := by
    simp only [ix,det,loc,sub,add,scale]
    congr 1
    grind
  have hy : iy c (loc c v q n) =
      (det c.u (sub q c.origin) + n*det c.u (sub v c.drift))/c.d := by
    simp only [iy,det,loc,sub,add,scale]
    congr 1
    grind
  have bound : limitAt c q ≤ n := Nat.le_trans (waitEnough hq c) (Nat.le_add_right _ _)
  unfold limitAt at bound
  simp only [Locked,derive]
  rw [hx,hy]
  exact ⟨readyAt hd (by omega),readyAt hd (by omega)⟩

#print axioms Region.Layer.clear_iff
#print axioms Region.Layer.derive_ready
end Region.Layer
