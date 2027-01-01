import Directions
import LayerInput
set_option autoImplicit false
set_option maxHeartbeats 1600000
namespace Region.Layer
open Space

def fleet (xs : List P) : List Cut → List (P × P)
  | [] => []
  | c::cs => (top c xs).map (fun p => (p,c.delta)) ++ fleet (rest c xs) cs

def core (xs : List P) : List Cut → List P
  | [] => xs
  | c::cs => core (rest c xs) cs

theorem core_ok {w : Spec} {xs : List P} {cs : List Cut} (h : test w xs cs = true) :
    Region.verify (core xs cs) w = true := by
  induction cs generalizing xs with
  | nil => exact h
  | cons c cs ih =>
    rw [test,Bool.and_eq_true] at h
    exact ih h.2

theorem splitCycle {w : Spec} {xs : List P} {cs : List Cut}
    (h : test w xs cs = true) (n : Nat) (q : P) :
    onCell (atPhase w 0 n xs cs) q ↔
      onCell (run (live (core xs cs)) (n*w.period)) q ∨
      ∃ a ∈ fleet xs cs, q = add a.1 (scale n a.2) := by
  induction cs generalizing xs with
  | nil =>
    change Region.verify xs w = true at h
    simp only [atPhase,core,fleet,Nat.zero_add,← verify_board h,
      List.not_mem_nil,false_and,exists_false,or_false]
  | cons c cs ih =>
    rw [test,Bool.and_eq_true] at h
    have left : onCell (shift (scale n c.delta) (live (simulate (top c xs) 0))) q ↔
        sub q (scale n c.delta) ∈ top c xs := by
      rw [simCorrect,run]
      exact live_spec (top c xs) (sub q (scale n c.delta))
    rw [show onCell (atPhase w 0 n xs (c::cs)) q ↔
        onCell (shift (scale n c.delta) (live (simulate (top c xs) 0))) q ∨
        onCell (atPhase w 0 n (rest c xs) cs) q by
          simp only [onCell,atPhase,union,Bool.or_eq_true],left,ih h.2]
    simp only [core,fleet,List.mem_append,List.mem_map]
    constructor
    · rintro (e|b|⟨a,fa,ea⟩)
      · refine .inr ⟨(_,c.delta), .inl ⟨_,e,rfl⟩,?_⟩
        ext <;> simp [add,sub]
      · exact .inl b
      · exact .inr ⟨a,.inr fa,ea⟩
    · rintro (b|⟨a,(⟨p,hp,rfl⟩|fa),ea⟩)
      · exact .inr (.inl b)
      · left
        rw [ea]
        simpa [sub,add,← P.ext_iff] using hp
      · exact .inr (.inr ⟨a,fa,ea⟩)

def tip (a : P × P) (n : Nat) := add a.1 (scale n a.2)

theorem proj_tip (h : P) (a : P × P) (n : Nat) :
    proj h (tip a n) = proj h a.1 + (n:Int)*proj h a.2 := by
  simp only [tip,proj,add,scale]; grind

-- For times n ≥ N, test a support line advancing at speed s, optionally
-- with a single maximizer q+n*v. Every check here involves finite data.
def upper (c : Chart) (xs : List P) (cs : List Cut) (N : Nat) (h : P) (s : Int)
    (z : P × P) (unique : Bool) :=
  cone c h s &&
  ((core xs cs).all fun a => decide (proj h a < proj h z.1 ∨
    (unique = false ∧ proj h a = proj h z.1))) &&
  ((fleet xs cs).all fun a => decide (a = z ∨
    (proj h a.2 ≤ s ∧ proj h (tip a N) < proj h (tip z N)))) &&
  decide (proj h z.2 = s)

theorem upper_sound {w : Spec} (zero : w.start = 0) {xs : List P} {cs : List Cut}
    (ok : test w xs cs = true) {N : Nat} {h : P} {s : Int} {z : P × P} {unique : Bool}
    (u : upper w.c xs cs N h s z unique = true) {n : Nat} (hn : N ≤ n)
    (p : P) (hp : onCell (atPhase w 0 n xs cs) p) :
    proj h p ≤ proj h (tip z n) ∧
      (unique = true → proj h p = proj h (tip z n) → p = tip z n) := by
  simp only [upper,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq] at u
  obtain ⟨⟨⟨hc,hcore⟩,hf⟩,rate⟩ := u
  rw [splitCycle ok] at hp
  rcases hp with hb|⟨a,ha,rfl⟩
  · obtain ⟨q,hq,le⟩ := body_bound (core_ok ok) zero h s hc 0 (Region.verified (core_ok ok)).positive
      n p (by simpa using hb)
    rw [run] at hq
    have h0 := hcore q ((live_spec _ _).mp hq)
    rw [proj_tip,rate]
    rcases h0 with hi|⟨rfl,hi⟩
    · exact ⟨by omega,by intro _ _; omega⟩
    · exact ⟨by omega,by simp⟩
  · rcases hf a ha with rfl|⟨slow,lt⟩
    · exact ⟨Int.le_refl _,fun _ _ => rfl⟩
    change proj h (tip a n) ≤ _ ∧ _
    have e : proj h (tip a n) < proj h (tip z n) := by
      rw [proj_tip,proj_tip,rate] at lt ⊢
      have slow' := Int.mul_le_mul_of_nonneg_left slow (show 0 ≤ (n:Int)-N by omega)
      rw [Int.sub_mul,Int.sub_mul] at slow'
      omega
    exact ⟨by omega,fun _ he => False.elim ((Int.ne_of_lt e) he)⟩

#print axioms Region.Layer.upper_sound
end Region.Layer
