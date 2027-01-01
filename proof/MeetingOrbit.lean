-- Build the orbit of the travellers without running the background or
-- waiting for the two objects to reach one another.
import MeetingCheck
set_option autoImplicit false
set_option maxHeartbeats 2200000
namespace SuperCA.Meeting.Job
open Region Space Region.Layer

def pieces (x : Job) (r n : Nat) : List P :=
  if n < x.m then
    moved (simulate x.a r) x.da n ++ moved (simulate x.b r) x.db n
  else if n < x.m+x.len then simulate x.entry (r+(n-x.m)*x.p)
  else moved (simulate x.final r) x.vel (n-(x.m+x.len))

theorem translated {xs : List P} {p : Nat} {d : P}
    (ok : run (live xs) p = shift d (live xs)) (r n : Nat) :
    run (live xs) (r+n*p) = live (moved (simulate xs r) d n) := by
  rw [period_run ok,moved,live_map,simCorrect]

namespace Valid
variable {x : Job} (v : Valid x)
include v

theorem arriving : run x.initial (x.m*x.p) = live x.entry := by
  rw [initial,prefix_union v.hp v.split _ (Nat.le_refl _),entry,joined,moved,moved,live_map,live_map]
  have first := period_run v.first 0 x.m
  have second := period_run v.second 0 x.m
  rw [Nat.zero_add,run] at first second
  rw [first,second]

theorem leaving : run x.initial ((x.m+x.len)*x.p) = live x.final := by
  rw [Nat.add_mul,run_add,v.arriving,final,simCorrect]

theorem exactPieces (r n : Nat) (hr : r < x.p) :
    run x.initial (r+n*x.p) = live (x.pieces r n) := by
  unfold pieces
  split
  · next hn =>
    have le := Nat.mul_le_mul_right x.p (show n+1 ≤ x.m from hn)
    rw [Nat.add_mul,Nat.one_mul] at le
    rw [initial,prefix_union v.hp v.split _ (by omega),joined,
        translated v.first,translated v.second]
  split
  · have e : r+n*x.p = x.m*x.p + (r+(n-x.m)*x.p) := by
      have := Nat.mul_le_mul_right x.p (by omega : x.m ≤ n)
      rw [Nat.sub_mul]
      omega
    rw [e,run_add,v.arriving,simCorrect]
  have e : r+n*x.p = (x.m+x.len)*x.p + (r+(n-(x.m+x.len))*x.p) := by
    have := Nat.mul_le_mul_right x.p (by omega : x.m+x.len ≤ n)
    rw [Nat.sub_mul]
    omega
  rw [e,run_add,v.leaving,translated v.returns]

theorem margin (r n : Nat) (hr : r < x.p) :
    Margin x.h (n*x.speed) (live (x.pieces r n)) (run (live x.body) r) := by
  unfold pieces
  split
  · rw [joined,moved,moved,live_map,live_map,simCorrect,simCorrect]
    have a := (v.left r hr).later v.sa n
    have b := (v.right r hr).later v.sb n
    rw [Int.zero_add] at a b
    exact a.join b
  split
  · rw [simCorrect]
    have h := v.middle r (n-x.m) hr (by omega)
    rw [Nat.add_sub_of_le (by omega : x.m ≤ n)] at h
    exact h
  have h := (v.middle r x.len hr (Nat.le_refl _)).later v.sv (n-(x.m+x.len))
  rw [Nat.add_comm r,run_add,← simCorrect x.entry,← Int.add_mul,← Int.natCast_add,
    Nat.add_sub_of_le (by omega : x.m+x.len ≤ n)] at h
  rw [moved,live_map,simCorrect]
  exact h

theorem apart (t : Nat) : Works (run x.initial t) (run (live x.body) t) := by
  have hr := Nat.mod_lt t v.hp
  rw [splitTime v.hp t,v.exactPieces _ _ hr]
  exact Apart.works (patch_side ((v.margin _ _ hr).clear v.bound hr))

theorem full (r n : Nat) (hr : r < x.p) :
    run (union x.initial (live x.body)) (r+n*x.p) =
      union (live (x.pieces r n)) (Region.query x.body x.base (r+n*x.p)) := by
  rw [Works.runEq v.apart,v.exactPieces r n hr,verify_board v.verified]

theorem count (r n : Nat) (hr : r < x.p) :
    Population (run (union x.initial (live x.body)) (r+n*x.p))
      ((distinct (x.pieces r n)).length + (x.base.coef r).eval n) := by
  rw [Works.runEq v.apart]
  have body := ((verify_quadratic v.verified r hr).2 n).1
  rw [v.zero,Nat.zero_add] at body
  apply (v.apart (r+n*x.p)).count _ body
  rw [v.exactPieces r n hr,← live_distinct]
  exact ⟨_,distinctND _,rfl,live_spec _⟩
end Valid

#print axioms SuperCA.Meeting.Job.Valid.full
#print axioms SuperCA.Meeting.Job.Valid.count
end SuperCA.Meeting.Job
