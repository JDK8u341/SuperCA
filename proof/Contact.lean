-- An exact patch test for moving cells which share neighborhoods with the
-- growing region. The unbounded part is reduced to one finite set of phases
-- in the moving frame. The center cell must be disjoint for the census.
import Superposition
import PathExact
set_option autoImplicit false
set_option maxHeartbeats 2100000
namespace Region.Layer
open Space

def relativeTo (v : P) (n : Nat) (b : Board) : Board :=
  fun x y => b (x+(scale n v).x) (y+(scale n v).y)

theorem unshift (v : P) (n : Nat) (b : Board) :
    shift (scale n v) (relativeTo v n b) = b := by
  funext x y
  simp [shift,relativeTo]

def follows (v : P) (r : Nat) (xs : List P) : List Cut → P → Bool
  | [] => fun _ => true
  | c::cs =>
    let restOk := follows v r (rest c xs) cs
    let pts := simulate (top c xs) r
    fun q => (v == c.delta || pts.all (fun p => !meet q v p c.delta)) && restOk q

def stable (s : Path) (w : Spec) (v q : P) : Bool :=
  (List.range s.stride).all fun i =>
    let p := loc w.c v q (s.lead+i)
    locked w.c.hx (ix w.c p) s.axes.x && locked w.c.hy (iy w.c p) s.axes.y

theorem stable_ready {s : Path} {w : Spec} {v q : P} (h : stable s w v q = true) :
    Ready s w.c v q := by
  simpa only [stable,List.all_eq_true,List.mem_range,Bool.and_eq_true,Ready,Locked] using h

theorem alongChart {w : Spec} (zero : w.start = 0) {r : Nat} (hr : r < w.period)
    (v q : P) (xs : List P) (n : Nat) :
    relativeTo v n (atPhase w r n xs []) q.x q.y =
      dictionary (ph xs w) r (key w.c n (loc w.c v q n)) := by
  have locEq : sub (add q (scale n v)) (scale n w.c.drift) = loc w.c v q n := by
    ext <;> simp only [loc,sub,add,scale] <;> grind
  rw [relativeTo,atPhase,query,zero,ite_eq_right (by omega),Nat.sub_zero]
  change frame _ _ _ _ (add q (scale n v)).x (add q (scale n v)).y = _
  simp only [frame,worldKey,relative,Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt hr,
    Nat.add_mul_div_right _ _ (by omega : 0 < w.period),Nat.div_eq_of_lt hr,Nat.zero_add,
    show (⟨(add q (scale n v)).x,(add q (scale n v)).y⟩ : P) = add q (scale n v) from rfl,locEq]

theorem follow_at {w : Spec} (hc : valid w.c = true) (zero : w.start = 0)
    {s : Path} {v q : P} (hs : s.ok w.c v = true) (flat : slope s = 0)
    {r : Nat} (hr : r < w.period) {xs : List P} {cs : List Cut}
    (ok : follows v r xs cs q = true) (ready : Ready s w.c v q)
    (i : Nat) (hi : i < s.stride) (k : Nat) :
    let m := s.lead+i
    let n := m+k*s.stride
    relativeTo v m (atPhase w r m xs cs) q.x q.y =
      relativeTo v n (atPhase w r n xs cs) q.x q.y := by
  dsimp only
  induction cs generalizing xs with
  | nil =>
    have h := ready i hi
    rw [alongChart zero hr,alongChart zero hr,pathKey hc hs q _ h.1 h.2 k]
    simp only [flat,Int.mul_zero,Int.add_zero]
    rfl
  | cons c cs ih =>
    rw [follows,Bool.and_eq_true] at ok
    have tail := ih ok.2
    let moving := fun n => relativeTo v n (shift (scale n c.delta) (live (simulate (top c xs) r)))
    suffices ∀ n : Nat, moving n q.x q.y =
        (if v = c.delta then live (simulate (top c xs) r) q.x q.y else false) by
      change (moving _ q.x q.y || relativeTo v _ (atPhase w r _ (rest c xs) cs) q.x q.y) =
        (moving _ q.x q.y || relativeTo v _ (atPhase w r _ (rest c xs) cs) q.x q.y)
      rw [tail,this,this]
    intro n
    split
    next eq => simp [moving,relativeTo,shift,eq]
    next diff =>
      have h : (simulate (top c xs) r).all (fun p => !meet q v p c.delta) = true := by
        simpa [diff] using ok.1
      let z := sub (add q (scale n v)) (scale n c.delta)
      change live (simulate (top c xs) r) z.x z.y = false
      cases e : live (simulate (top c xs) r) z.x z.y with
      | false => rfl
      | true =>
        have no := List.all_eq_true.mp h z ((live_spec _ z).mp e)
        simp [met (q := q) (v := v) (n := n) (d := c.delta) (show sub _ _ = z from rfl)] at no

-- Cache the phase dictionaries once. The local rule can read the same
-- cell dozens of times, so recomputing a population at each read is costly.
inductive View where
  | chart (table : Std.HashMap Key Unit)
  | layer (d : P) (table : Std.HashMap P Unit) (tail : View)

def capture (w : Spec) (r : Nat) (b : List P) : List Cut → View
  | [] => .chart (Std.HashMap.unitOfList (ph b w r))
  | c::cs => .layer c.delta (Std.HashMap.unitOfList (simulate (top c b) r))
      (capture w r (rest c b) cs)

def View.draw (c : Chart) (n : Nat) : View → Board
  | .chart table => fun x y => table.contains (key c n (sub ⟨x,y⟩ (scale n c.drift)))
  | .layer d table tail =>
    union (shift (scale n d) (fun x y => table.contains ⟨x,y⟩)) (tail.draw c n)

theorem captured {w : Spec} (zero : w.start = 0) {r : Nat} (hr : r < w.period)
    (b : List P) (cs : List Cut) (n : Nat) :
    (capture w r b cs).draw w.c n = atPhase w r n b cs := by
  induction cs generalizing b with
  | nil =>
    funext x y
    rw [capture,View.draw,atPhase,query,zero,ite_eq_right (by omega),Nat.sub_zero]
    simp only [tailFrame,frame,worldKey,relative,Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt hr,
      Nat.add_mul_div_right _ _ (by omega : 0 < w.period),Nat.div_eq_of_lt hr,Nat.zero_add]
    rw [Bool.eq_iff_iff]
    simp only [dictionary,Std.HashMap.contains_iff_mem,Std.HashMap.mem_unitOfList,
      List.contains_iff_mem,List.any_eq_true,decide_eq_true_eq]
    constructor
    · exact fun e => ⟨_,e,rfl⟩
    · rintro ⟨k,h,e⟩; exact e ▸ h
  | cons x xs ih =>
    rw [capture,View.draw,atPhase,ih]
    congr 2
    funext i j
    rw [Bool.eq_iff_iff,Std.HashMap.contains_iff_mem,Std.HashMap.mem_unitOfList]
    rfl

def compatiblePhase (s : Path) (v : P) (w : Spec) (r : Nat)
    (a b : List P) (cs : List Cut) : Bool :=
  let u := simulate a r
  let other := follows v r b cs
  let table := capture w r b cs
  (u.all (fun p => (near p).all (fun q => other q && stable s w v q))) &&
    (List.range (s.lead+s.stride)).all fun n =>
      let base := relativeTo v n (table.draw w.c n)
      u.all fun p => localRule p (live u) base

theorem compatiblePhase_sound {w : Spec} (hc : valid w.c = true) (zero : w.start = 0)
    {s : Path} {v : P} (hs : s.ok w.c v = true) (flat : slope s = 0)
    {r : Nat} (hr : r < w.period) {a b : List P} {cs : List Cut}
    (ok : compatiblePhase s v w r a b cs = true) (n : Nat) :
    Works (shift (scale n v) (run (live a) r)) (atPhase w r n b cs) := by
  simp only [compatiblePhase,captured zero hr,Bool.and_eq_true,List.all_eq_true,List.mem_range] at ok
  suffices Works (live (simulate a r)) (relativeTo v n (atPhase w r n b cs)) by
    have h := this.translate (scale n v)
    rw [unshift,simCorrect] at h
    exact h
  apply local_sound
  intro p hp
  by_cases early : n < s.lead
  · exact ok.2 n (by omega) p hp
  have pos : 0 < s.stride := (of_decide_eq_true hs).1
  let i := (n-s.lead)%s.stride
  let k := (n-s.lead)/s.stride
  have hi : i < s.stride := Nat.mod_lt _ pos
  have eq : s.lead+i+k*s.stride = n := by
    unfold i k
    rw [Nat.add_assoc,Nat.mul_comm ((n-s.lead)/s.stride),Nat.mod_add_div,
      Nat.add_sub_of_le (by omega : s.lead ≤ n)]
  apply local_congr (ok.2 (s.lead+i) (by omega) p hp)
  intro q hq
  have z := ok.1 p hp q hq
  have same := follow_at hc zero hs flat hr z.1 (stable_ready z.2) i hi k
  dsimp only at same
  rwa [eq] at same

def contact (s : Path) (v : P) (w : Spec) (a b : List P) (cs : List Cut) : Bool :=
  s.ok w.c v && slope s == 0 && connects a (a.map (fun p => add p v)) w.period &&
    (List.range w.period).all fun r => compatiblePhase s v w r a b cs

theorem contact_sound {w : Spec} (hc : valid w.c = true) (zero : w.start = 0)
    {s : Path} {v : P} {a b : List P} {cs : List Cut} (hp : 0 < w.period)
    (other : ∀ r : Nat, r < w.period → ∀ n : Nat,
      run (live b) (r+n*w.period) = atPhase w r n b cs)
    (ok : contact s v w a b cs = true) :
    run (live a) w.period = shift v (live a) ∧
      ∀ t : Nat, Works (run (live a) t) (run (live b) t) := by
  simp only [contact,Bool.and_eq_true,beq_iff_eq,List.all_eq_true,List.mem_range] at ok
  have wrap := connected ok.1.2
  rw [live_map] at wrap
  refine ⟨wrap,fun t => ?_⟩
  let r := t%w.period
  let n := t/w.period
  have hr : r < w.period := Nat.mod_lt _ hp
  have et : t = r+n*w.period := by
    unfold r n
    rw [Nat.mul_comm,Nat.add_comm,Nat.div_add_mod]
  rw [et,period_run wrap,other r hr n]
  exact compatiblePhase_sound hc zero ok.1.1.1 ok.1.1.2 hr (ok.2 r hr) n

#print axioms Region.Layer.follow_at
#print axioms Region.Layer.contact_sound
end Region.Layer
