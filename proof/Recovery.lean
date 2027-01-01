-- Delayed interaction of two periodic components in front of a growing
-- background. The two-body collision takes four generations. From
-- generation 117+4k on, just the horizontal ship remains.
import Overtake
set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace Recovery
open Region Space Region.Layer SuperCA Overtake

def incoming := simulate gs 112 ++ simulate (ls false) 112
def packet (k j : Nat) := shift (common k) (run (live incoming) j)
def lastShip (k t : Nat) := union (right false k t) (run core t)

theorem entry : live incoming = fleet false 0 112 := by
  rw [incoming,joined,simCorrect,simCorrect,Overtake.fleet,left,right,zeroAhead,g,l,zeroOffset]

theorem exit : run (live incoming) 5 = right false 0 117 := by
  have link : connects incoming (simulate (ls false) 117) 5 = true := by native_decide
  rw [connected link,simCorrect,right,l,zeroOffset]

theorem edge : (List.range 6).all (fun j =>
    (simulate incoming j).all fun p => decide (135 ≤ p.x+p.y)) = true := by native_decide

theorem free (k j : Nat) (hj : j ≤ 5) :
    Works (packet k j) (run core (112+k*4+j)) := by
  apply Apart.works
  apply patch_side (h := v)
  intro p q hp hq
  have b := coreBound _ _ hq
  let r := sub p (common k)
  have bound := edge
  simp only [List.all_eq_true,List.mem_range,decide_eq_true_eq] at bound
  rw [packet,← simCorrect] at hp
  have a := bound j (by omega) r ((live_spec _ r).mp hp)
  simp only [r,sub,common] at a
  simp only [proj,v,Int.one_mul,show one ⟨1,1⟩ = 2 by decide]
  omega

theorem transition (k j : Nat) (hj : j ≤ 5) :
    actual false k (112+k*4+j) = union (packet k j) (run core (112+k*4+j)) := by
  induction j with
  | zero =>
    rw [Nat.add_zero,correctUntil _ _ _ (.inr (by omega)),predict,fleet_later,
      packet,run,entry]
  | succ j ih =>
    change step (actual false k (112+k*4+j)) = _
    rw [ih (by omega),(free k j (by omega)).stepEq,packet,move_step]
    rfl

theorem separate (k t : Nat) : Works (right false k t) (run core t) := by
  apply Apart.works
  apply patch_side (h := v)
  intro p q hp hq
  have a := (rightBound false k t p hp).1
  have b := coreBound t q hq
  simp only [proj,v,Int.one_mul,show one ⟨1,1⟩ = 2 by decide]
  omega

theorem tail (k t : Nat) (ht : 117+k*4 ≤ t) :
    actual false k t = lastShip k t := by
  obtain ⟨n,rfl⟩ : ∃ n, t = 117+k*4+n := ⟨t-(117+k*4),by omega⟩
  clear ht
  induction n with
  | zero =>
    rw [Nat.add_zero,lastShip,right_later,show 117+k*4 = 112+k*4+5 by omega,
      transition _ _ (by omega),packet,exit]
  | succ n ih =>
    change step (actual false k (117+k*4+n)) = _
    rw [ih,lastShip,(separate k _).stepEq]
    rfl

-- An exact board at any time. Only j = 0,1,2,3,4 reaches the middle case.
def corrected (k t : Nat) : Board :=
  if t < 112+k*4 then predict false k t
  else if t < 117+k*4 then union (packet k (t-(112+k*4))) (run core t)
  else lastShip k t

theorem allCells (k t : Nat) : actual false k t = corrected k t := by
  unfold corrected
  split
  · exact correctUntil _ _ _ (.inr (by omega))
  split
  · obtain ⟨j,rfl⟩ : ∃ j, t = 112+k*4+j := ⟨t-(112+k*4),by omega⟩
    rw [Nat.add_sub_cancel_left]
    exact transition _ _ (by omega)
  exact tail _ _ (by omega)

#print axioms Recovery.transition
#print axioms Recovery.tail
#print axioms Recovery.allCells
end Recovery
