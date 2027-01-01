-- The finite interaction can occur after an arbitrarily long prefix.
-- Once its output has settled, each phase again has an exact quadratic
-- with the same positive second difference as the chart alone.
import MeetingFile
import Growth
set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace SuperCA.Meeting
open Region Space Region.Layer

def recenter (q : Poly) (k extra : Nat) : Poly :=
  ⟨extra+q.eval k,q.first+k*q.second,q.second⟩

theorem eval_recenter (q : Poly) (k extra n : Nat) :
    (recenter q k extra).eval n = extra + q.eval (k+n) := by
  have e : choose2 (k+n) = choose2 k + k*n + choose2 n := by
    have a := twiceChoose k
    have b := twiceChoose n
    have c := twiceChoose (k+n)
    rw [show (k+n)*(k+n)=k*k+2*(k*n)+n*n by grind] at c
    omega
  simp only [recenter,Poly.eval,e]
  grind

theorem pieces_size (xs : List P) : Population (live xs) (distinct xs).length := by
  rw [← live_distinct xs]
  exact ⟨_,distinctND _,rfl,live_spec _⟩

def Job.tail (x : Job) (r : Nat) :=
  recenter (x.base.coef r) (x.m+x.len) (simulate x.final r).length

theorem Job.Valid.tailCount {x : Job} (v : x.Valid) (r n : Nat) (hr : r < x.p) :
    Population (run (union x.initial (live x.body)) (r+(x.m+x.len+n)*x.p))
      ((x.tail r).eval n) := by
  have whole := v.count r (x.m+x.len+n) hr
  have e : (distinct (x.pieces r (x.m+x.len+n))).length = (simulate x.final r).length := by
    apply population_unique (pieces_size _)
    rw [Job.pieces,ite_eq_right (by omega),ite_eq_right (by omega),moved,live_map]
    exact shift_count ⟨_,simND _ _,rfl,live_spec _⟩ _
  rw [e] at whole
  rw [Job.tail,eval_recenter]
  exact whole

theorem quadratic {xs : List P} {w : Model} (ok : check xs w = true) :
    Growth.Quadratic (live xs) := by
  let x := job xs w
  have v := Job.checked (x := x) ok
  apply Growth.exact (s := w.chart.start+(x.m+x.len)*x.p) (a := x.tail) v.hp
  intro r hr
  refine ⟨(verify_quadratic v.verified r hr).1,?_⟩
  intro n
  have e : w.chart.start+(x.m+x.len)*x.p+(r+n*x.p) =
      w.chart.start+(r+(x.m+x.len+n)*x.p) := by rw [Nat.add_mul (x.m+x.len) n]; omega
  rw [e,run_add,initial]
  exact v.tailCount r n hr

#print axioms SuperCA.Meeting.eval_recenter
#print axioms SuperCA.Meeting.quadratic
end SuperCA.Meeting
