-- Starting from two 64x64 files, parameterize a whole family of delayed
-- encounters. In the proof the board is the full integer plane. k is
-- unbounded, so the bounding box is allowed to depend on k.
import RunIndex
import Growth
set_option autoImplicit false
set_option maxHeartbeats 2200000
namespace Overtake
open Region Space Region.Layer SuperCA

def safeFile := include_str "../examples/overtake.txt"
def badFile := include_str "../examples/overtake-bad.txt"
def goodCert := include_str "../certificates/overtake.scj"
def badCert := include_str "../certificates/rejected/overtake-bad.scj"
def plain := cells (include_str "../examples/rectangle.txt")
def core := live plain
def root := simulate plain 56
def c : Spec := { Region.program (include_str "../certificates/rectangle.scr") with start := 0 }
def gs := (cells safeFile).filter fun p => decide (53 ≤ p.x)
def ls (ok : Bool) := (cells (if ok then safeFile else badFile)).filter fun p => decide (55 ≤ p.y)
def g := live gs
def l (ok : Bool) := live (ls ok)
def v : P := ⟨1,1⟩
def d : P := ⟨2,0⟩
def ahead (k : Nat) : P := ⟨k,0⟩
def offset (k : Nat) : P := ⟨0,k⟩
def common (k : Nat) : P := ⟨2*k,k⟩
def left (k t : Nat) := run (shift (ahead k) g) t
def right (ok : Bool) (k t : Nat) := run (shift (offset k) (l ok)) t
def fleet (ok : Bool) (k t : Nat) := union (left k t) (right ok k t)
def predict (ok : Bool) (k t : Nat) := union (fleet ok k t) (run core t)
def actual (ok : Bool) (k t : Nat) := run (predict ok k 0) t

theorem certified : verifyFile safeFile goodCert = true ∧ verifyFile badFile badCert = false := by
  native_decide

theorem lowerCore : Region.verify root c = true ∧ c.period = 4 ∧ cone c.c v 2 = true := by
  native_decide

def prefixBound : Bool := (List.range 60).all fun t =>
  (simulate plain t).all fun q => decide (q.x+q.y ≤ 70+2*((t/4:Nat):Int))

theorem early_core : prefixBound = true := by native_decide

theorem coreBound (t : Nat) (p : P) (hit : run core t p.x p.y = true) :
    p.x+p.y ≤ 70+2*((t/4:Nat):Int) := by
  have early (r : Nat) (hr : r < 60) (q : P) (h : run core r q.x q.y = true) :
      q.x+q.y ≤ 70+2*((r/4:Nat):Int) := by
    have ok := early_core
    simp only [prefixBound,List.all_eq_true,List.mem_range,decide_eq_true_eq] at ok
    rw [core,← simCorrect] at h
    exact ok r hr q ((live_spec _ q).mp h)
  by_cases short : t < 56
  · exact early t (by omega) p hit
  have dom := body_bound lowerCore.1 rfl v 2 lowerCore.2.2
  rw [lowerCore.2.1,root,simCorrect] at dom
  let r := t%4
  let n := t/4-14
  have eq : t = 56+(r+n*4) := by unfold r n; omega
  rw [eq,run_add] at hit
  have hr : r < 4 := by unfold r;omega
  obtain ⟨q,hq,le⟩ := dom r hr n p hit
  rw [← run_add] at hq
  have b := early _ (by omega) q hq
  simp only [proj,v,Int.one_mul] at le
  unfold n at le
  omega

theorem motion : run g 4 = shift v g ∧ ∀ ok : Bool, run (l ok) 4 = shift d (l ok) := by
  have move : connects gs (gs.map (fun p => add p v)) 4 = true ∧
      ∀ ok : Bool, connects (ls ok) ((ls ok).map (fun p => add p d)) 4 = true := by native_decide
  constructor
  · rw [g,connected move.1,live_map]
  · intro ok
    rw [l,connected (move.2 ok),live_map]

def limits : Bool := (List.range 4).all fun r =>
  ((simulate gs r).all fun p => decide (78 ≤ p.x+p.y ∧ p.y ≤ 29 ∧ p.x ≤ 57)) &&
  [true,false].all fun ok =>
    (simulate (ls ok) r).all fun p => decide (78 ≤ p.x+p.y ∧ 56 ≤ p.y ∧ 26 ≤ p.x)

theorem small : limits = true := by native_decide

theorem leftBound (k t : Nat) (p : P) (hit : left k t p.x p.y = true) :
    78+2*((t/4:Nat):Int) ≤ p.x+p.y ∧ p.y ≤ 29+((t/4:Nat):Int) ∧ p.x ≤ 57+k+((t/4:Nat):Int) := by
  have h := small
  simp only [limits,List.all_eq_true,List.mem_range,Bool.and_eq_true,decide_eq_true_eq] at h
  let q := sub (sub p (ahead k)) (scale (t/4:Nat) v)
  have e := (h (t%4) (by omega)).1 q
  rw [left,move_run,show t=t%4+t/4*4 by omega,period_run motion.1,g,← simCorrect] at hit
  have b := e ((live_spec _ q).mp hit)
  simp only [q,sub,ahead,scale,v,Int.mul_one] at b
  omega

theorem rightBound (ok : Bool) (k t : Nat) (p : P) (hit : right ok k t p.x p.y = true) :
    78+2*((t/4:Nat):Int) ≤ p.x+p.y ∧ 56+k ≤ p.y ∧ 26+2*((t/4:Nat):Int) ≤ p.x := by
  have h := small
  simp only [limits,List.all_eq_true,List.mem_range,Bool.and_eq_true,decide_eq_true_eq] at h
  let q := sub (sub p (offset k)) (scale (t/4:Nat) d)
  have e := (h (t%4) (by omega)).2 ok (by cases ok <;> simp) q
  rw [right,move_run,show t=t%4+t/4*4 by omega,period_run (motion.2 ok),l,← simCorrect] at hit
  have b := e ((live_spec _ q).mp hit)
  simp only [q,sub,offset,scale,d,Int.mul_zero] at b
  omega

theorem bodyFree (ok : Bool) (k t : Nat) : Works (fleet ok k t) (run core t) := by
  apply Apart.works
  apply patch_side (h := v)
  intro p q hp hq
  have high := coreBound t q hq
  rw [fleet,union,Bool.or_eq_true] at hp
  have low := hp.elim (fun a => (leftBound k t p a).1) (fun b => (rightBound ok k t p b).1)
  simp only [proj,v,Int.one_mul,show one ⟨1,1⟩ = 2 by decide]
  omega


-- Every four generations both ships advance. Delaying the encounter
-- by k periods uses only nonnegative translations of the initial ships.
theorem left_later (t k : Nat) : left k (t+k*4) = shift (common k) (left 0 t) := by
  rw [left,left,move_run,move_run,period_run motion.1]
  funext x y
  simp only [shift,scale,v,ahead,common,Int.natCast_zero]
  congr 1 <;> omega

theorem right_later (ok : Bool) (t k : Nat) :
    right ok k (t+k*4) = shift (common k) (right ok 0 t) := by
  rw [right,right,move_run,move_run,period_run (motion.2 ok)]
  funext x y
  simp only [shift,scale,d,offset,common,Int.natCast_zero]
  congr 1 <;> omega

theorem fleet_later (ok : Bool) (t k : Nat) :
    fleet ok k (t+k*4) = shift (common k) (fleet ok 0 t) := by
  rw [fleet,left_later,right_later]
  rfl

def checkRange (ok : Bool) : Bool :=
  (List.range (if ok then 160 else 112)).all fun t =>
    let small := simulate gs t
    let other := live (simulate (ls ok) t)
    small.all fun p => localRule p (live small) other

theorem meetCheck : ∀ ok : Bool, checkRange ok = true := by native_decide

theorem zeroAhead (a : Board) : shift (ahead 0) a = a := by
  funext x y
  simp [shift,ahead]

theorem zeroOffset (a : Board) : shift (offset 0) a = a := by
  funext x y
  simp [shift,offset]

theorem pair_zero (ok : Bool) (t : Nat) (limit : ok = true ∨ t < 112) :
    Works (left 0 t) (right ok 0 t) := by
  by_cases soon : t < (if ok then 160 else 112)
  · have h := meetCheck ok
    rw [checkRange,List.all_eq_true] at h
    have hit := local_sound (List.all_eq_true.mp (h t (List.mem_range.mpr soon)))
    rw [left,right,zeroAhead,move_run,g,l,← simCorrect,← simCorrect]
    rw [zeroOffset]
    exact hit
  have late : 160 ≤ t := by cases ok <;> simp_all
  apply Apart.works
  apply patch_side (h := ⟨-1,0⟩)
  intro p q hp hq
  have hi := (leftBound 0 t p hp).2.2
  have lo := (rightBound ok 0 t q hq).2.2
  rw [show one ⟨-1,0⟩ = 1 by decide]
  simp only [proj,Int.neg_one_mul,Int.zero_mul,Int.add_zero]
  omega

theorem pair (ok : Bool) (k t : Nat) (limit : ok = true ∨ t < 112+k*4) :
    Works (left k t) (right ok k t) := by
  by_cases early : t < k*4
  · apply Apart.works
    apply patch_side (h := ⟨0,-1⟩)
    intro p q hp hq
    have hi := (leftBound k t p hp).2.1
    have lo := (rightBound ok k t q hq).2.1
    rw [show one ⟨0,-1⟩ = 1 by decide]
    simp only [proj,Int.neg_one_mul,Int.zero_mul,Int.zero_add]
    omega
  obtain ⟨u,rfl⟩ : ∃ u, t = u+k*4 := ⟨t-k*4,by omega⟩
  rw [left_later,right_later]
  exact (pair_zero ok u (limit.imp_right (fun _ => by omega))).translate _

theorem correctUntil (ok : Bool) (k t : Nat) (limit : ok = true ∨ t < 113+k*4) :
    actual ok k t = predict ok k t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    have early := limit.imp_right (show t+1 < 113+k*4 → t < 113+k*4 by omega)
    change step (actual ok k t) = _
    rw [ih early,predict,(bodyFree ok k t).stepEq,fleet,
      (pair ok k t (limit.imp_right (fun _ => by omega))).stepEq]
    rfl

theorem safeForever (k t : Nat) : actual true k t = predict true k t :=
  correctUntil true k t (.inl rfl)

theorem difference :
    step (fleet false 0 112) 83 56 = true ∧ fleet false 0 113 83 56 = false := by
  have small : ∀ t : Nat, fleet false 0 t =
      union (live (simulate gs t)) (live (simulate (ls false) t)) := by
    intro t
    rw [fleet,left,right,zeroAhead,g,l,move_run,simCorrect,simCorrect]
    rw [zeroOffset]
  rw [small,small]
  native_decide

theorem firstError (k : Nat) :
    actual false k (113+k*4) (83+2*k) (56+k) = true ∧
      predict false k (113+k*4) (83+2*k) (56+k) = false := by
  have off : run core (113+k*4) (83+2*k) (56+k) = false := by
    cases h : run core (113+k*4) (83+2*k) (56+k) with
    | false => rfl
    | true =>
      have impossible := coreBound (113+k*4) ⟨83+2*k,56+k⟩ h
      dsimp at impossible
      omega
  constructor
  · rw [show 113+k*4 = (112+k*4)+1 by omega]
    change step (actual false k (112+k*4)) _ _ = true
    rw [correctUntil _ _ _ (.inr (by omega)),predict,(bodyFree false k _).stepEq,
      union,Bool.or_eq_true]
    left
    rw [fleet_later,move_step]
    simpa [shift,common] using difference.1
  · rw [predict,union,off,fleet_later]
    simpa [shift,common] using difference.2

theorem arbitrarilyLate (n : Nat) : ∃ k t : Nat, n < t ∧
    (∀ j : Nat, j < t → actual false k j = predict false k j) ∧
      actual false k t ≠ predict false k t := by
  refine ⟨n,113+n*4,by omega,fun j hj => correctUntil false n j (.inr hj),?_⟩
  intro eq
  have h := (firstError n).1
  rw [eq,(firstError n).2] at h
  contradiction


theorem joined (xs ys : List P) : live (xs++ys) = union (live xs) (live ys) := by
  funext x y
  rw [Bool.eq_iff_iff,union,Bool.or_eq_true,live_spec _ ⟨x,y⟩,live_spec _ ⟨x,y⟩,
    live_spec _ ⟨x,y⟩,List.mem_append]

def file (ok : Bool) := if ok then safeFile else badFile

theorem original (ok : Bool) : live (cells (file ok)) = predict ok 0 0 := by
  have checked : ∀ b : Bool,
      sameLive (distinct (cells (file b))) ((gs++ls b)++plain) = true := by native_decide
  rw [← live_distinct (cells (file ok)),sameLive_sound (distinctND _) (checked ok),joined,joined]
  rw [predict,fleet,left,right,run,run,run,zeroAhead,zeroOffset]
  rfl

theorem files (ok : Bool) (t : Nat) : run (live (cells (file ok))) t = actual ok 0 t := by
  rw [original]
  rfl

theorem exactlyAt113 : run (live (cells badFile)) 113 83 56 = true ∧
    predict false 0 113 83 56 = false := by
  change run (live (cells (file false))) _ _ _ = true ∧ _
  rw [files]
  simpa using firstError 0

def countParts (t : Nat) : Nat :=
  (simulate gs t).length + (simulate (ls true) t).length + (simulate plain t).length

theorem countAll (k t : Nat) : Population (actual true k t) (countParts t) := by
  have sim (xs : List P) :
      Population (run (live xs) t) (simulate xs t).length := by
    rw [← simCorrect]; exact ⟨_,simND _ _,rfl,live_spec _⟩
  rw [safeForever]
  refine (bodyFree true k t).count ((pair true k t (.inl rfl)).count ?_ ?_) (sim plain)
  · rw [left,move_run]; exact shift_count (sim gs) _
  · rw [right,move_run]; exact shift_count (sim (ls true)) _

theorem quadratic (k : Nat) : Growth.Quadratic (predict true k 0) := by
  obtain ⟨T,L,U,hl,hu,cert⟩ := Growth.certified (file_sound certified.1).accepted
  refine ⟨T,L,U,hl,hu,fun t h => ?_⟩
  obtain ⟨m,count,low,high⟩ := cert t h
  change Population (run (live (cells (file true))) t) m at count
  rw [files] at count
  have e := population_unique count (countAll 0 t)
  rw [e] at low high
  exact ⟨_,countAll k t,low,high⟩

#print axioms Overtake.quadratic
#print axioms Overtake.exactlyAt113
#print axioms Overtake.safeForever
#print axioms Overtake.arbitrarilyLate
end Overtake
