import PathExact
set_option autoImplicit false
set_option maxHeartbeats 2400000
namespace Region.Layer
open Space

theorem phase_nonneg (xs : List P) (w : Spec) (r : Nat) :
    ∀ a ∈ ph xs w r, 0 ≤ a.band := by
  intro a ha
  obtain ⟨p,_,rfl⟩ := List.mem_map.mp ((mem_distinct _ a).mp ha)
  simp only [key]
  omega

theorem trace_complete {w : Spec} (hc : valid w.c = true) (zero : w.start = 0)
    {s : Path} {v q : P} (hs : s.ok w.c v = true) (ready : Ready s w.c v q)
    {r : Nat} (hr : r < w.period) {xs : List P} {cs : List Cut}
    (off : ∀ n : Nat, atPhase w r n xs cs (add q (scale n v)).x (add q (scale n v)).y = false) :
    trace s v w r xs cs q = true := by
  induction cs generalizing xs with
  | nil =>
    apply (clear_iff hc hs (phase_nonneg xs w r)).mpr
    refine ⟨ready,fun n hn => ?_⟩
    have e := off n
    have locEq : sub (add q (scale n v)) (scale n w.c.drift) = loc w.c v q n := by
      ext <;> simp only [loc,sub,add,scale] <;> grind
    rw [atPhase,query,zero,ite_eq_right (by omega),Nat.sub_zero] at e
    change frame _ _ _ _ (add q (scale n v)).x (add q (scale n v)).y = false at e
    simp only [frame,worldKey,relative,Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt hr,
      Nat.add_mul_div_right _ _ (by omega : 0 < w.period),Nat.div_eq_of_lt hr,Nat.zero_add,
      show (⟨(add q (scale n v)).x,(add q (scale n v)).y⟩ : P) = add q (scale n v) from rfl,
      locEq,dictionary] at e
    simp at e
    exact e _ hn rfl
  | cons c cs ih =>
    simp only [atPhase,union,Bool.or_eq_false_iff] at off
    rw [trace,Bool.and_eq_true,List.all_eq_true]
    refine ⟨fun p hp => ?_,ih (fun n => (off n).2)⟩
    simp only [Bool.not_eq_true',Bool.eq_false_iff]
    intro collision
    obtain ⟨n,h⟩ := (meet_iff _ _ _ _).mp collision
    have mem := (live_spec _ p).mpr hp
    rw [← h] at mem
    exact absurd mem (by rw [show live (simulate (top c xs) r)
      (sub (add q (scale n v)) (scale n c.delta)).x
      (sub (add q (scale n v)) (scale n c.delta)).y = false from (off n).1]; decide)

theorem connects_iff (a b : List P) (t : Nat) :
    connects a b t = true ↔ run (live a) t = live b := by
  refine ⟨connected,fun eq => ?_⟩
  have length := population_unique (b := run (live a) t) (m := (simulate a t).length)
    (n := (distinct b).length)
    (by rw [← simCorrect]; exact ⟨_,simND _ _,rfl,live_spec _⟩)
    (by rw [eq,← live_distinct b]; exact ⟨_,distinctND _,rfl,live_spec _⟩)
  rw [connects,sameLive,show march (distinct a) t = simulate a t by
    simpa only [simulate,Nat.zero_add] using march_eq a 0 t]
  rw [Bool.and_eq_true,beq_iff_eq,List.all_eq_true]
  refine ⟨length,fun p hp => ?_⟩
  have mem := (live_spec _ p).mpr hp
  rw [simCorrect,eq] at mem
  rw [Std.HashMap.contains_iff_mem,Std.HashMap.mem_unitOfList,List.contains_iff_mem]
  exact (live_spec b p).mp mem

theorem near_bounds {p q : P} (h : q ∈ near p) :
    (p.x-2 ≤ q.x ∧ q.x ≤ p.x+2) ∧ (p.y-2 ≤ q.y ∧ q.y ≤ p.y+2) := by
  obtain ⟨i,hi,m⟩ := List.mem_flatMap.mp h
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp m
  simp only [List.mem_range] at hi hj
  dsimp only
  omega

theorem disjoint {a b : Board} {p q : P} (h : Apart a b)
    (ha : a p.x p.y = true) (x : p.x-2 ≤ q.x ∧ q.x ≤ p.x+2)
    (y : p.y-2 ≤ q.y ∧ q.y ≤ p.y+2) : b q.x q.y = false := by
  let z : P := ⟨(p.x+q.x)/2,(p.y+q.y)/2⟩
  rcases h z with left|right
  · have off := left (p.x-z.x) (p.y-z.y) (by unfold z; dsimp; omega)
      (by unfold z; dsimp; omega)
    rw [show z.x+(p.x-z.x)=p.x by omega,show z.y+(p.y-z.y)=p.y by omega,ha] at off
    contradiction
  · have off := right (q.x-z.x) (q.y-z.y) (by unfold z; dsimp; omega)
      (by unfold z; dsimp; omega)
    rwa [show z.x+(q.x-z.x)=q.x by omega,show z.y+(q.y-z.y)=q.y by omega] at off

def neighborhood (a : List P) (p : Nat) :=
  (List.range p).flatMap fun r => (simulate a r).flatMap near

theorem safe_iff {w : Spec} (hc : valid w.c = true) (zero : w.start = 0)
    {s : Path} {v : P} {a b : List P} {cs : List Cut}
    (hp : 0 < w.period)
    (other : ∀ r : Nat, r < w.period → ∀ n : Nat,
      run (live b) (r+n*w.period) = atPhase w r n b cs)
    (hs : s.ok w.c v = true)
    (ready : ∀ q ∈ neighborhood a w.period, Ready s w.c v q) :
    safe s v w a b cs = true ↔
      run (live a) w.period = shift v (live a) ∧
        ∀ t : Nat, Apart (run (live a) t) (run (live b) t) := by
  refine ⟨safe_sound hc zero hp other,?_⟩
  rintro ⟨wrap,sep⟩
  simp only [safe,Bool.and_eq_true,List.all_eq_true,List.mem_range,connects_iff,live_map]
  refine ⟨⟨hs,wrap⟩,fun r hr p h q hq => ?_⟩
  have good := ready q (List.mem_flatMap.mpr ⟨r,List.mem_range.mpr hr,List.mem_flatMap.mpr ⟨p,h,hq⟩⟩)
  apply trace_complete hc zero hs good hr
  intro n
  have apart := sep (r+n*w.period)
  rw [other r hr n,period_run wrap,← simCorrect] at apart
  have shape : shift (scale n v) (live (simulate a r)) (add p (scale n v)).x
      (add p (scale n v)).y = true := by
    simp only [shift,add,Int.add_sub_cancel]
    exact (live_spec _ p).mpr h
  have := near_bounds hq
  exact disjoint (p := add p (scale n v)) (q := add q (scale n v)) apart shape
    (by simp only [add]; omega) (by simp only [add]; omega)

-- Complete decision for a proposed moving group and a certified remainder.
-- The theorem includes all phases and all future cycles. No stride or
-- lead limits are imposed on this reference construction.
theorem decide_path {w : Spec} (hc : valid w.c = true) (zero : w.start = 0)
    {v lo hi : P} {a b : List P} {cs : List Cut} (hp : 0 < w.period)
    (other : ∀ r : Nat, r < w.period → ∀ n : Nat,
      run (live b) (r+n*w.period) = atPhase w r n b cs) :
    safe (derive w.c v lo hi (neighborhood a w.period)) v w a b cs = true ↔
      run (live a) w.period = shift v (live a) ∧
        ∀ t : Nat, Apart (run (live a) t) (run (live b) t) :=
  safe_iff hc zero hp other (derive_ok hc _ _ _ _) (fun _ h => derive_ready hc _ _ _ h)

#print axioms Region.Layer.trace_complete
#print axioms Region.Layer.decide_path
end Region.Layer
