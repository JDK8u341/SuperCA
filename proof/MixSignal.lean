-- A temporal filter is tested by two properties. It commutes with finite
-- differences, and its last argument matters when its earlier inputs agree.
-- No computability or resource bound is assumed for the proposed recurrence.
import GeoDifference
set_option autoImplicit false
set_option maxHeartbeats 2500000
namespace SuperCA.Mix.Signal
open Geometric

abbrev Series := Nat → Int
abbrev Filter := Series → Series
def delta (p : Nat) (f : Series) : Series := fun t => f (t+p)-f t
def third (p : Nat) (f : Series) := delta p (delta p (delta p f))

def Ambiguity (f : Series) : Prop :=
  ∀ T n p, 0 < p → ∃ s t, T ≤ s ∧ s < t ∧ s%p = t%p ∧
    (∀ i, i < n → f (s+i) = f (t+i)) ∧ f (s+n) ≠ f (t+n)

def Periodic (f : Series) (T p : Nat) := ∀ t, T ≤ t → f (t+p) = f t

structure Sensitive (a : Filter) (n : Nat) : Prop where
  exchange : ∀ p f, a (delta p f) = delta p (a f)
  last : ∀ f s t, (∀ i, i < n → f (s+i) = f (t+i)) →
    f (s+n) ≠ f (t+n) → a f s ≠ a f t

theorem same {f : Series} {T p s t : Nat} (per : Periodic f T p)
    (late : T ≤ s) (lt : s < t) (phase : s%p = t%p) : f s = f t := by
  have shift (n : Nat) : f (s+p*n) = f s := by
    induction n with
    | zero => simp
    | succ n ih => rw [Nat.mul_succ,← Nat.add_assoc,per _ (by omega),ih]
  have a := Nat.mod_add_div s p
  have b := Nat.mod_add_div t p
  have e : s+p*(t/p-s/p) = t := by
    rw [Nat.mul_sub]; omega
  exact e ▸ (shift (t/p-s/p)).symm

theorem Periodic.step {f : Series} {T p : Nat} (per : Periodic f T p) (d : Nat) :
    Periodic (delta d f) T p := by
  intro t ht
  unfold delta
  rw [Nat.add_right_comm t p d,per (t+d) (by omega),per t ht]

theorem obstruction {f : Series} {r : Nat} (h : Ambiguity (third r f))
    {a : Filter} {n : Nat} (ha : Sensitive a n) (T p : Nat) (hp : 0 < p) :
    ¬ Periodic (a f) T p := by
  intro regular
  have per : Periodic (a (third r f)) T p := by
    rw [third,ha.exchange,ha.exchange,ha.exchange]
    exact ((regular.step r).step r).step r
  obtain ⟨s,t,late,lt,phase,agree,diff⟩ := h T n p hp
  exact ha.last _ s t agree diff (same per late lt phase)

def order (d : Nat) : Nat → Filter
  | 0 => id
  | k+1 => fun f => delta d (order d k f)

theorem commute (d p : Nat) (f : Series) : delta d (delta p f) = delta p (delta d f) := by
  funext t
  simp only [delta,Nat.add_right_comm t d p]
  omega

theorem endpoint {d : Nat} (hd : 0 < d) (k : Nat) (f : Series) (s t : Nat)
    (h : ∀ i, i < k*d → f (s+i) = f (t+i)) :
    order d k f s - order d k f t = f (s+k*d) - f (t+k*d) := by
  induction k generalizing s t with
  | zero => simp [order]
  | succ k ih =>
    rw [Nat.succ_mul] at h ⊢
    have prev := ih s t (fun i hi => h i (by omega))
    rw [h _ (by omega),Int.sub_self] at prev
    have after := ih (s+d) (t+d) (by
      intro i hi
      rw [Nat.add_assoc,Nat.add_assoc]
      exact h _ (by omega))
    rw [Nat.add_assoc s,Nat.add_assoc t,Nat.add_comm d (k*d)] at after
    simp only [order,delta]
    omega

theorem order_sensitive {d : Nat} (hd : 0 < d) (k : Nat) : Sensitive (order d k) (k*d) := by
  constructor
  · intro p f
    induction k with
    | zero => rfl
    | succ k ih => simp only [order,ih]; exact commute ..
  · intro f s t h e
    have b := endpoint hd k f s t h
    omega

theorem difference_eq (f : Nat → Nat) (d k : Nat) :
    order d k (fun t => f t) = difference d f k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    funext s
    simp only [order,ih,delta,difference]

-- Arbitrary integer coefficients, including gaps, and a nonzero final
-- coefficient. Clearing denominators also handles rational coefficients.
def linear (last : Int) : List Int → Filter
  | [] => fun f t => last * f t
  | a::as => fun f t => a*f t + linear last as f (t+1)

theorem linear_sensitive {last : Int} (ne : last ≠ 0) (as : List Int) :
    Sensitive (linear last as) as.length := by
  induction as with
  | nil =>
    constructor
    · intro p f; funext t; simp only [linear,delta,Int.mul_sub]
    · intro f s t _ diff eq
      simp only [List.length_nil,Nat.add_zero] at diff
      exact diff (Int.eq_of_mul_eq_mul_left ne eq)
  | cons a as ih =>
    constructor
    · intro p f; funext t
      simp only [linear,ih.exchange,delta,Int.mul_sub,Nat.add_right_comm t p 1]
      omega
    · intro f s t agree diff eq
      rw [List.length_cons] at agree diff
      have atZero := agree 0 (by omega)
      rw [Nat.add_zero,Nat.add_zero] at atZero
      have rest := ih.last f (s+1) (t+1) (by
        intro i hi
        rw [Nat.add_assoc,Nat.add_assoc]
        exact agree _ (by omega)) (by
        rw [Nat.add_assoc,Nat.add_assoc,Nat.add_comm 1 as.length]
        exact diff)
      simp only [linear,atZero] at eq
      omega

#print axioms SuperCA.Mix.Signal.obstruction
#print axioms SuperCA.Mix.Signal.order_sensitive
#print axioms SuperCA.Mix.Signal.linear_sensitive
end SuperCA.Mix.Signal
