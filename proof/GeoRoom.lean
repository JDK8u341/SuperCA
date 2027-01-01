-- Finite checks of all subphases in a tick. The moving-ship test
-- uses a minimum displacement and remains valid for every larger one.
import GeoTick
import BlockPages
set_option autoImplicit false
set_option maxHeartbeats 2500000
namespace SuperCA.Geometric
open Region Space Region.Layer Streams

def follow (xs : Row) (r : Nat) : Nat → List Pic
  | 0 => []
  | p+1 => Blocks.extract xs r :: follow (Blocks.next xs) (r+1) p

theorem follow_at (xs : Row) (r p t : Nat) (ht : t < p) :
    (follow xs r p)[t]? = some (Blocks.extract (Blocks.walk xs t) (r+t)) := by
  induction p generalizing xs r t with
  | zero => omega
  | succ p ih =>
    cases t with
    | zero => rw [follow,List.getElem?_cons_zero,Blocks.walk,Nat.add_zero]
    | succ t =>
      rw [follow,List.getElem?_cons_succ,ih _ _ _ (by omega),Blocks.walk]
      rw [Nat.add_right_comm r 1 t,Nat.add_assoc]

def trace (xs : Pic) (p : Nat) := (follow (Blocks.init xs) 0 p).toArray

theorem trace_at (xs : Pic) {p t : Nat} (h : t < p) :
    Index.get (trace xs p) t = Blocks.simulate xs t := by
  rw [trace,Index.get,List.getElem?_toArray,follow_at _ _ _ _ h,Nat.zero_add]
  rfl

def ahead (h : P) (d : Int) (xs ys : Pic) :=
  Meeting.gap h (-(d*proj h h)) xs ys

theorem ahead_ok {h : P} {d : Int} {xs ys : Pic} (ok : ahead h d xs ys = true) :
    Separated h (move h d (live xs)) (live ys) := by
  intro p q hp hq
  have m := Meeting.gap_sound (show Meeting.gap _ _ _ _ = true from ok)
  have l := m (sub p (scale d h)) q hp hq
  have := project h p d
  omega

theorem at_zero {h : P} {xs ys : Pic} (ok : ahead h 0 xs ys = true) :
    Separated h (live xs) (live ys) := by
  simpa only [move_zero] using ahead_ok ok

theorem blank (r : Nat) : atTime [] r = empty := by
  induction r with
  | zero => rfl
  | succ r ih =>
    change step (atTime [] r) = _
    rw [ih]; rfl

theorem blank_front (h : P) (b : Board) : Separated h empty b := by
  intro p q hp
  contradiction

theorem blank_back (h : P) (b : Board) : Separated h b empty := by
  intro p q hp hq
  contradiction

def Farther : Option Int → Option Int → Prop
  | none,none => True
  | some a,some b => a ≤ b
  | _,_ => False

theorem same_distance (d : Option Int) : Farther d d := by
  cases d <;> simp [Farther]

namespace Engine

structure Law (a : Engine) : Prop extends Mobile a where
  pos : 0 < a.tick
  slow : 0 < a.speed
  faster : a.speed < a.gap
  present : ∀ r : Nat, r < a.tick → ∃ q : P, atTime a.word r q.x q.y = true
  spaced : ∀ r : Nat, r < a.tick →
    Separated a.axis (move a.axis a.gap (atTime a.word r)) (atTime a.word r)

def Source (a : Engine) (c : Pic) := ∀ r : Nat, r < a.tick →
    Separated a.axis (atTime a.word r) (atTime c r) ∧
    Separated a.axis (atTime a.ship r) (atTime c r)

def Buffer (a : Engine) (tip : Pic) (d : Option Int) := ∀ r : Nat, r < a.tick →
    Separated a.axis (move a.axis a.gap (atTime tip r)) (atTime a.word r) ∧
    Separated a.axis (passenger a.axis (carry d a.gap) (atTime a.ship r)) (atTime a.word r) ∧
    Separated a.axis (passenger a.axis d (atTime a.ship r)) (atTime tip r)

theorem Buffer.later {a : Engine} {tip : Pic} {d e : Option Int}
    (h : a.Buffer tip d) (le : Farther d e) : a.Buffer tip e := by
  cases d <;> cases e <;> simp only [Farther] at le <;> try contradiction
  · exact h
  · intro r hr
    obtain ⟨v,b,c⟩ := h r hr
    simp only [carry,Option.map_some,passenger] at *
    exact ⟨v,farther b (by omega),farther c le⟩

theorem safe {a : Engine} {c tip : Pic} {d : Option Int} {k : Nat}
    (law : a.Law) (hc : a.Source c) (buf : a.Buffer tip d)
    (base : k = 0 → tip = [] ∧ Farther (some 0) d) : a.Safe c tip k d := by
  intro r hr
  obtain ⟨f,g,h⟩ := buf r hr
  have endRoom : Separated a.axis (move a.axis a.gap (a.cargo tip d r)) (atTime a.word r) := by
    rw [cargo,move_union,slide]
    exact joint g f
  refine ⟨⟨law.present r hr,law.spaced r hr,endRoom⟩,(hc r hr).1,?_,h⟩
  intro zero
  obtain ⟨eq,le⟩ := base zero
  cases d with
  | none => contradiction
  | some d =>
    rw [cargo,eq,blank,unitRight,passenger]
    have ship := (hc r hr).2
    rw [← move_zero a.axis (atTime a.ship r)] at ship
    exact farther ship le

def test (a : Engine) :=
  let ws := trace a.word a.tick
  0 < a.tick && 0 < a.speed && a.speed < a.gap &&
  Blocks.connects a.word (a.word.map fun q => add q (scale a.gap a.axis)) a.tick &&
  Blocks.connects a.ship (a.ship.map fun q => add q (scale a.speed a.axis)) a.tick &&
  (List.range a.tick).all fun r =>
    let w := Index.get ws r
    !w.isEmpty && ahead a.axis a.gap w w

theorem test_ok {a : Engine} (ok : a.test = true) : a.Law := by
  simp only [test,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,List.mem_range,
    Bool.not_eq_true',List.isEmpty_eq_false_iff] at ok
  obtain ⟨⟨⟨⟨⟨pos,slow⟩,faster⟩,w⟩,s⟩,each⟩ := ok
  refine ⟨⟨?_,?_⟩,pos,slow,faster,?_,?_⟩
  · rw [atTime,Blocks.connected w,live_map]; rfl
  · rw [atTime,Blocks.connected s,live_map]; rfl
  · intro r hr
    have h := (each r hr).1
    rw [trace_at _ hr] at h
    obtain ⟨q,hq⟩ := List.exists_mem_of_ne_nil _ h
    exact ⟨q,by rw [atTime,← Blocks.simCorrect,live_spec]; exact hq⟩
  · intro r hr
    have h := (each r hr).2
    rw [trace_at _ hr] at h
    rw [atTime,← Blocks.simCorrect]
    exact ahead_ok h

def sourceCheck (a : Engine) (c : Pic) :=
  let ws := trace a.word a.tick
  let ss := trace a.ship a.tick
  let cs := trace c a.tick
  (List.range a.tick).all fun r =>
    ahead a.axis 0 (Index.get ws r) (Index.get cs r) &&
    ahead a.axis 0 (Index.get ss r) (Index.get cs r)

theorem source_ok {a : Engine} {c : Pic} (ok : a.sourceCheck c = true) : a.Source c := by
  simp only [sourceCheck,List.all_eq_true,List.mem_range,Bool.and_eq_true] at ok
  intro r hr
  have t := ok r hr
  simp only [trace_at _ hr] at t
  simp only [atTime,← Blocks.simCorrect]
  exact ⟨at_zero t.1,at_zero t.2⟩

def bufferCheck (a : Engine) (tip : Pic) (d : Option Int) :=
  let ws := trace a.word a.tick
  let ss := trace a.ship a.tick
  let ts := trace tip a.tick
  (List.range a.tick).all fun r =>
    let t := Index.get ts r
    let w := Index.get ws r
    let s := Index.get ss r
    ahead a.axis a.gap t w &&
      match d with
      | none => true
      | some z => ahead a.axis (z+a.gap) s w && ahead a.axis z s t

theorem buffer_ok {a : Engine} {tip : Pic} {d : Option Int}
    (ok : a.bufferCheck tip d = true) : a.Buffer tip d := by
  simp only [bufferCheck,List.all_eq_true,List.mem_range,Bool.and_eq_true] at ok
  intro r hr
  have t := ok r hr
  simp only [trace_at _ hr] at t
  simp only [atTime,← Blocks.simCorrect]
  refine ⟨ahead_ok t.1,?_⟩
  cases d with
  | none => exact ⟨blank_front _ _,blank_front _ _⟩
  | some z =>
    simp only [Bool.and_eq_true] at t
    exact ⟨ahead_ok t.2.1,ahead_ok t.2.2⟩

#print axioms SuperCA.Geometric.Engine.test_ok
#print axioms SuperCA.Geometric.Engine.safe
#print axioms SuperCA.Geometric.Engine.buffer_ok
end Engine
end SuperCA.Geometric
