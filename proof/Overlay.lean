-- Local separation, translation and disjoint population on the infinite plane.
import Counts
import Chunks
set_option autoImplicit false
set_option maxHeartbeats 1800000
namespace Region.Layer
open Space

def proj (h p : P) : Int := h.x*p.x + h.y*p.y
def union (a b : Board) : Board := fun x y => a x y || b x y
def shift (v : P) (a : Board) : Board := fun x y => a (x-v.x) (y-v.y)

def Separated (h : P) (a b : Board) : Prop :=
  ∀ p q : P, a p.x p.y = true → b q.x q.y = true →
    proj h q + 2*one h < proj h p

theorem move_step (v : P) (a : Board) : step (shift v a) = shift v (step a) := by
  funext x y
  apply stepCongr _ _ ⟨x,y⟩ ⟨x-v.x,y-v.y⟩
  intro i j _ _
  simp only [shift]
  congr 1 <;> omega

theorem move_run (v : P) (a : Board) (t : Nat) :
    run (shift v a) t = shift v (run a t) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    change step (run (shift v a) t) = shift v (step (run a t))
    rw [ih,move_step]

theorem period_run {a : Board} {v : P} {period : Nat}
    (wrap : run a period = shift v a) (r n : Nat) :
    run a (r+n*period) = shift (scale n v) (run a r) := by
  induction n with
  | zero => funext x y; simp [shift,scale]
  | succ n ih =>
    rw [Nat.succ_mul,← Nat.add_assoc,Nat.add_comm _ period,run_add,wrap,move_run,ih]
    funext x y
    simp only [shift,scale,Int.natCast_add,Int.natCast_one]
    congr 1 <;> grind

def EmptyAt (a : Board) (p : P) : Prop :=
  ∀ i j : Int, -1 ≤ i ∧ i ≤ 1 → -1 ≤ j ∧ j ≤ 1 → a (p.x+i) (p.y+j) = false

theorem project_unit (h p : P) (i j : Int) (hi : -1 ≤ i ∧ i ≤ 1) (hj : -1 ≤ j ∧ j ≤ 1) :
    proj h p - one h ≤ proj h ⟨p.x+i,p.y+j⟩ ∧
    proj h ⟨p.x+i,p.y+j⟩ ≤ proj h p + one h := by
  have z := unitDet ⟨i,j⟩ ⟨-h.y,h.x⟩ hi hj
  simp only [one,det,Int.natAbs_neg] at z
  unfold proj one
  dsimp only
  rw [Int.mul_add,Int.mul_add,Int.mul_comm h.x i,Int.mul_comm h.y j]
  rw [Int.mul_neg] at z
  omega

theorem patch_side {a b : Board} {h : P} (sep : Separated h a b) (p : P) :
    EmptyAt a p ∨ EmptyAt b p := by
  by_cases low : EmptyAt a p
  · exact Or.inl low
  · right
    intro u v hu hv
    have q := project_unit h p u v hu hv
    cases eq : b (p.x+u) (p.y+v) with
    | false => rfl
    | true =>
      apply False.elim
      apply low
      intro i j hi hj
      have r := project_unit h p i j hi hj
      cases ex : a (p.x+i) (p.y+j) with
      | false => rfl
      | true =>
        have := sep ⟨p.x+i,p.y+j⟩ ⟨p.x+u,p.y+v⟩ ex eq
        omega

theorem step_empty {a : Board} {p : P} (e : EmptyAt a p) : step a p.x p.y = false :=
  stepCongr a (fun _ _ => false) p p e

def Apart (a b : Board) := ∀ p : P, EmptyAt a p ∨ EmptyAt b p

theorem apart_step {a b : Board} (sep : Apart a b) :
    step (union a b) = union (step a) (step b) := by
  funext x y
  let p : P := ⟨x,y⟩
  rcases sep p with e|e
  · change step _ p.x p.y = (step a p.x p.y || step b p.x p.y)
    rw [step_empty e,Bool.false_or]
    apply stepCongr _ _ p p
    intro i j hi hj
    simp [union,e i j hi hj]
  · change step _ p.x p.y = (step a p.x p.y || step b p.x p.y)
    rw [step_empty e,Bool.or_false]
    apply stepCongr _ _ p p
    intro i j hi hj
    simp [union,e i j hi hj]

theorem step_union {a b : Board} {h : P} (sep : Separated h a b) :
    step (union a b) = union (step a) (step b) := apart_step (patch_side sep)

theorem apart_run {a b : Board}
    (sep : ∀ t : Nat, Apart (run a t) (run b t)) (t : Nat) :
    run (union a b) t = union (run a t) (run b t) := by
  induction t with
  | zero => rfl
  | succ t ih => rw [run,ih,apart_step (sep t)]; rfl

theorem union_run {a b : Board} {h : P}
    (sep : ∀ t : Nat, Separated h (run a t) (run b t)) (t : Nat) :
    run (union a b) t = union (run a t) (run b t) := apart_run (fun r => patch_side (sep r)) t

theorem shift_count {a : Board} {n : Nat} (ha : Population a n) (v : P) :
    Population (shift v a) n := by
  obtain ⟨xs,nd,len,h⟩ := ha
  refine ⟨xs.map (fun p => add p v),?_,by simp [len],?_⟩
  · apply mapND _ nd
    intro p q eq
    have x := congrArg P.x eq
    have y := congrArg P.y eq
    simp only [add] at x y
    ext <;> omega
  · intro p
    change a (sub p v).x (sub p v).y = true ↔ _
    rw [h,List.mem_map]
    constructor
    · exact fun hp => ⟨_,hp,by ext <;> simp [add,sub]⟩
    · rintro ⟨q,hq,rfl⟩
      simpa [add,sub] using hq

theorem apart_count {a b : Board} {n m : Nat} (sep : Apart a b)
    (ha : Population a n) (hb : Population b m) : Population (union a b) (n+m) := by
  obtain ⟨xs,nd,len,hx⟩ := ha
  obtain ⟨ys,nd',len',hy⟩ := hb
  refine ⟨xs++ys,List.nodup_append.mpr ⟨nd,nd',?_⟩,by simp [len,len'],?_⟩
  · rintro p hp q hq rfl
    rcases sep p with ha|hb
    · have f := ha 0 0 (by omega) (by omega)
      simp [(hx p).mpr hp] at f
    · have f := hb 0 0 (by omega) (by omega)
      simp [(hy p).mpr hq] at f
  · intro p
    simp only [union,Bool.or_eq_true,hx p,hy p,List.mem_append]

theorem union_count {a b : Board} {n m : Nat} {h : P} (sep : Separated h a b)
    (ha : Population a n) (hb : Population b m) : Population (union a b) (n+m) :=
  apart_count (patch_side sep) ha hb

#print axioms Region.Layer.union_run
end Region.Layer
