-- Compare support lines at one phase. A strict margin of twice the
-- L1 length of the normal makes every Moore neighbourhood one-sided.
import LayerCheck
import SearchCache
set_option autoImplicit false
set_option maxHeartbeats 1800000
namespace SuperCA.Meeting
open Region Space Region.Layer

def Margin (h : P) (extra : Int) (a b : Board) : Prop :=
  ∀ p q : P, a p.x p.y = true → b q.x q.y = true →
    proj h q + extra + 2*one h < proj h p

def gap (h : P) (extra : Int) (a b : List P) : Bool :=
  match (b.map (proj h)).max? with
  | none => true
  | some z => a.all fun p => decide (z + extra + 2*one h < proj h p)

theorem gap_sound {h : P} {s : Int} {a b : List P} (ok : gap h s a b = true) :
    Margin h s (live a) (live b) := by
  intro p q hp hq
  have incl : proj h q ∈ b.map (proj h) := List.mem_map_of_mem ((live_spec b q).mp hq)
  unfold gap at ok
  split at ok
  · next e =>
    rw [List.max?_eq_none_iff.mp e] at incl
    contradiction
  · next z e =>
    have bound := (List.max?_eq_some_iff.mp e).2 _ incl
    have right := of_decide_eq_true (List.all_eq_true.mp ok p ((live_spec a p).mp hp))
    omega

theorem moveProj (p h d : P) (n : Nat) :
    proj h (sub p (scale n d)) + n * proj h d = proj h p := by
  simp only [proj,sub,scale]
  grind

theorem Margin.later {a b : Board} {s v : Int} {h d : P} (m : Margin h s a b)
    (speed : v ≤ proj h d) (n : Nat) :
    Margin h (s+n*v) (shift (scale n d) a) b := by
  intro p q hp hq
  have x := m (sub p (scale n d)) q hp hq
  have y := Int.mul_le_mul_of_nonneg_left speed (Int.natCast_nonneg n)
  have e := moveProj p h d n
  omega

theorem Margin.join {a b z : Board} {h : P} {s : Int}
    (x : Margin h s a z) (y : Margin h s b z) : Margin h s (union a b) z := by
  intro p q hp hq
  rw [union,Bool.or_eq_true] at hp
  exact hp.elim (fun f => x p q f hq) (fun f => y p q f hq)

theorem Margin.clear {a z : Board} {h : P} {p r n : Nat} {v : Int}
    (m : Margin h (n*v) a (run z r)) (bound : Dominated p z h v) (hr : r < p) :
    Separated h a (run z (r+n*p)) := by
  intro x y hx hy
  obtain ⟨q,hq,le⟩ := bound r hr n y hy
  have before := m x q hx hq
  omega

-- The loss of clearance is linear in the cycle count. Testing at the
-- last incoming cycle covers every earlier one, however large skip is.
theorem incoming {a b : Board} {h da db : P} {skip n : Nat}
    (m : Margin h ((skip-1 : Nat)*(proj h db-proj h da)) a b)
    (closing : 0 ≤ proj h db-proj h da) (hn : n < skip) :
    Separated h (shift (scale n da) a) (shift (scale n db) b) := by
  intro x y hx hy
  have e := m (sub x (scale n da)) (sub y (scale n db)) hx hy
  have z := Int.mul_le_mul_of_nonneg_right
    (Int.ofNat_le.mpr (show n ≤ skip-1 by omega)) closing
  rw [Int.mul_sub] at z
  have a1 := moveProj x h da n
  have b1 := moveProj y h db n
  omega

theorem splitTime {p : Nat} (_hp : 0 < p) (t : Nat) : t = t%p+t/p*p := by
  rw [Nat.mul_comm (t/p),Nat.mod_add_div]

theorem prefix_union {a b : Board} {p skip : Nat} (hp : 0 < p)
    (early : ∀ r n : Nat, r < p → n < skip →
        Apart (run a (r+n*p)) (run b (r+n*p)))
    (t : Nat) (time : t ≤ skip*p) :
    run (union a b) t = union (run a t) (run b t) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    have atTime : Apart (run a t) (run b t) := by
      rw [splitTime hp t]
      exact early _ _ (Nat.mod_lt _ hp) ((Nat.div_lt_iff_lt_mul hp).mpr time)
    rw [run,ih (by omega),apart_step atTime]
    rfl

def moved (xs : List P) (d : P) (n : Nat) := xs.map (fun p => add p (scale n d))
def wraps (xs : List P) (d : P) (p : Nat) :=
  connects xs (xs.map (fun q => add q d)) p

theorem wraps_sound {xs : List P} {d : P} {p : Nat} (ok : wraps xs d p = true) :
    run (live xs) p = shift d (live xs) := by rw [connected ok,live_map]

theorem joined (xs ys : List P) : live (xs++ys) = union (live xs) (live ys) := by
  funext x y
  rw [Bool.eq_iff_iff,union,Bool.or_eq_true,live_spec _ ⟨x,y⟩,live_spec _ ⟨x,y⟩,
    live_spec _ ⟨x,y⟩,List.mem_append]

#print axioms SuperCA.Meeting.incoming
#print axioms SuperCA.Meeting.prefix_union
end SuperCA.Meeting
