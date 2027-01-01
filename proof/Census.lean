-- A closed count through the delayed encounter. The correction table
-- has constant size even when the first wrong prediction is beyond UInt64.
import Recovery
import Beyond
set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace Recovery
open Region Space Region.Layer SuperCA Overtake

def base := Region.program (include_str "../certificates/rectangle.scr")
def bodyCount (t : Nat) := Region.count plain base t
def horizontal (t : Nat) := 9+3*(t%2)
def together (j : Nat) := ([14,18,14,15,11] : List Nat)[j]?.getD 0
def extra (k t : Nat) :=
  if t < 112+k*4 then 5+horizontal t
  else if t < 117+k*4 then together (t-(112+k*4))
  else horizontal t
def size (k t : Nat) := extra k t + bodyCount t

theorem checkBase : Region.verify plain base = true := by native_decide
theorem body (t : Nat) : Population (run core t) (bodyCount t) :=
  Region.verify_population checkBase t

theorem sparse_count (xs : List P) (t : Nat) :
    Population (run (live xs) t) (simulate xs t).length := by
  rw [← simCorrect]
  exact ⟨_,simND _ _,rfl,live_spec _⟩

theorem masses : (List.range 4).all (fun r =>
    (simulate gs r).length == 5 &&
    (simulate (ls false) r).length == horizontal r) = true ∧
    (List.range 5).all (fun j =>
    (simulate incoming j).length == together j) = true := by native_decide

theorem glider (k t : Nat) : Population (left k t) 5 := by
  have h := masses.1
  simp only [List.all_eq_true,List.mem_range,Bool.and_eq_true,beq_iff_eq] at h
  rw [left,move_run,show t=t%4+t/4*4 by omega,period_run motion.1]
  apply shift_count
  apply shift_count
  rw [← (h (t%4) (by omega)).1]
  exact sparse_count _ _

theorem ship (k t : Nat) : Population (right false k t) (horizontal t) := by
  have h := masses.1
  simp only [List.all_eq_true,List.mem_range,Bool.and_eq_true,beq_iff_eq] at h
  have n := (h (t%4) (by omega)).2
  rw [show horizontal (t%4) = horizontal t by unfold horizontal; omega] at n
  rw [← n,right,move_run]
  have orbit : run (l false) t =
      shift (scale (t/4:Nat) d) (run (l false) (t%4)) := by
    rw [← period_run (motion.2 false),show t%4+t/4*4=t by omega]
  rw [orbit]
  exact shift_count (shift_count (sparse_count _ _) _) _

theorem population (k t : Nat) : Population (actual false k t) (size k t) := by
  unfold size extra
  split
  · rw [correctUntil false k t (.inr (by omega))]
    exact (bodyFree false k t).count ((pair false k t (.inr (by omega))).count
      (glider k t) (ship k t)) (body t)
  split
  · obtain ⟨j,rfl⟩ : ∃ j, t=112+k*4+j := ⟨t-(112+k*4),by omega⟩
    have h := masses.2
    simp only [List.all_eq_true,List.mem_range,beq_iff_eq] at h
    rw [transition _ _ (by omega),Nat.add_sub_cancel_left,← h j (by omega)]
    exact (free k j (by omega)).count (shift_count (sparse_count _ _) _) (body _)
  · rw [tail k t (by omega)]
    exact (separate k t).count (ship k t) (body t)

theorem growth (k : Nat) : Growth.Quadratic (predict false k 0) := by
  have seed : check plain (.chart base) = true := checkBase
  obtain ⟨T,L,U,hl,hu,h⟩ := Growth.certified seed
  refine ⟨T+117+k*4,L,U+12,hl,by omega,fun t ht => ?_⟩
  obtain ⟨m,hm,a,b⟩ := h t (by omega)
  have e := population_unique hm (body t)
  rw [e] at a b
  refine ⟨_,population k t,?_,?_⟩
  · exact Nat.le_trans a (Nat.mul_le_mul_left L (Nat.le_add_left _ _))
  · have pos : 0 < t*t := Nat.mul_pos (by omega) (by omega)
    simp only [size,extra,ite_eq_right (show ¬t < 112+k*4 by omega),
      ite_eq_right (show ¬t < 117+k*4 by omega),horizontal,Nat.add_mul]
    omega

theorem firstExcess (k : Nat) :
    size k (113+k*4) = 5+horizontal (113+k*4)+bodyCount (113+k*4)+1 := by
  simp only [size,extra,ite_eq_right (show ¬113+k*4 < 112+k*4 by omega),
    ite_eq_left (show 113+k*4 < 117+k*4 by omega),horizontal,
    show 113+k*4-(112+k*4) = 1 by omega,show together 1=18 by decide +kernel]
  omega

theorem finiteExample : Population (actual false 4034 16249) 66137755 := by
  have h : size 4034 16249 = 66137755 := by native_decide
  rw [← h]
  exact population _ _

theorem afterUInt64 (t : Nat) :
    Population (run (live Beyond.initial) t) (size Beyond.delay (t+1)) := by
  rw [Beyond.trajectory]
  exact population _ _

theorem boundary : Population (run (live Beyond.initial) (2^64))
    85070591730234616022640976484473241871 := by
  have h : size Beyond.delay (2^64+1) = 85070591730234616022640976484473241871 := by
    native_decide
  rw [← h]
  exact afterUInt64 _

#print axioms Recovery.population
#print axioms Recovery.growth
#print axioms Recovery.boundary
end Recovery
