-- A chart, two incoming periodic components and an outgoing translation.
-- The joint episode is replayed locally from its entry state, with no
-- iteration through the skipped cycles. No catalogue of Life objects.
import MeetingBounds
set_option autoImplicit false
set_option maxHeartbeats 2200000
namespace SuperCA.Meeting
open Region Space Region.Layer

structure Plan where
  skip : Nat
  span : Nat
  away : P
  between : P
  outgoing : P
  first : Cut
  second : Cut
  deriving Inhabited, Repr

structure Job where
  plan : Plan
  base : Spec
  a : List P
  b : List P
  body : List P

namespace Job
abbrev p (x : Job) := x.base.period
abbrev h (x : Job) := x.plan.away
abbrev q (x : Job) := x.plan.between
abbrev da (x : Job) := x.plan.first.delta
abbrev db (x : Job) := x.plan.second.delta
abbrev vel (x : Job) := x.plan.outgoing
abbrev m (x : Job) := x.plan.skip
abbrev len (x : Job) := x.plan.span

def rate (c : Chart) (h : P) :=
  proj h c.drift + max (proj h c.u).natAbs (proj h c.v).natAbs
def speed (x : Job) := rate x.base.c x.h
def approach (x : Job) := proj x.q x.db - proj x.q x.da

def initial (x : Job) := union (live x.a) (live x.b)
def entry (x : Job) := moved x.a x.da x.m ++ moved x.b x.db x.m
def final (x : Job) := simulate x.entry (x.len*x.p)

def phaseOK (x : Job) (a b z packet : Nat → List P) (r : Nat) : Bool :=
  let ground := z r
  gap x.h 0 (a r) ground && gap x.h 0 (b r) ground &&
    (x.m == 0 || gap x.q ((x.m-1 : Nat)*x.approach) (a r) (b r)) &&
    (List.range (x.len+1)).all fun j =>
      gap x.h ((x.m+j : Nat)*x.speed) (packet (r+j*x.p)) ground

def phases (x : Job) : Bool :=
  let a := Discover.observe x.a x.p
  let b := Discover.observe x.b x.p
  let z := Discover.observe x.body x.p
  let e := x.entry
  let contact := Discover.observe e ((x.len+1)*x.p)
  (List.range x.p).all (x.phaseOK (Discover.lookup x.a a) (Discover.lookup x.b b)
    (Discover.lookup x.body z) (Discover.lookup e contact))

def check (x : Job) : Bool :=
  x.base.start == 0 && Region.verify x.body x.base &&
  cone x.base.c x.h x.speed &&
  decide (x.speed ≤ proj x.h x.da ∧ x.speed ≤ proj x.h x.db ∧
          x.speed ≤ proj x.h x.vel ∧ (x.m = 0 ∨ 0 ≤ x.approach)) &&
  wraps x.a x.da x.p && wraps x.b x.db x.p && wraps x.final x.vel x.p && x.phases

structure Valid (x : Job) : Prop where
  zero : x.base.start = 0
  verified : Region.verify x.body x.base = true
  hp : 0 < x.p
  bound : Dominated x.p (live x.body) x.h x.speed
  first : run (live x.a) x.p = shift x.da (live x.a)
  second : run (live x.b) x.p = shift x.db (live x.b)
  returns : run (live x.final) x.p = shift x.vel (live x.final)
  sa : x.speed ≤ proj x.h x.da
  sb : x.speed ≤ proj x.h x.db
  sv : x.speed ≤ proj x.h x.vel
  left : ∀ r, r < x.p → Margin x.h 0 (run (live x.a) r) (run (live x.body) r)
  right : ∀ r, r < x.p → Margin x.h 0 (run (live x.b) r) (run (live x.body) r)
  split : ∀ r n : Nat, r < x.p → n < x.m →
    Apart (run (live x.a) (r+n*x.p)) (run (live x.b) (r+n*x.p))
  middle : ∀ r j : Nat, r < x.p → j ≤ x.len →
    Margin x.h ((x.m+j : Nat)*x.speed) (run (live x.entry) (r+j*x.p)) (run (live x.body) r)

theorem checked {x : Job} (ok : x.check = true) : x.Valid := by
  simp only [check,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at ok
  obtain ⟨⟨⟨⟨⟨⟨⟨zero,cert⟩,coneOk⟩,sa,sb,sv,closing⟩,a⟩,b⟩,f⟩,obs⟩ := ok
  have first := wraps_sound a
  have second := wraps_sound b
  simp only [phases,Discover.lookup_eq,List.all_eq_true,List.mem_range,
    phaseOK,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq] at obs
  refine ⟨zero,cert,(Region.verified cert).positive,body_bound cert zero _ _ coneOk,
    first,second,wraps_sound f,sa,sb,sv,?_,?_,?_,?_⟩
  · intro r hr
    rw [← simCorrect,← simCorrect]
    exact gap_sound (obs r hr).1.1.1
  · intro r hr
    rw [← simCorrect,← simCorrect]
    exact gap_sound (obs r hr).1.1.2
  · intro r n hr hn
    have nonzero : x.m ≠ 0 := Nat.ne_of_gt (Nat.zero_lt_of_lt hn)
    have dist := gap_sound ((obs r hr).1.2.resolve_left nonzero)
    rw [simCorrect,simCorrect] at dist
    rw [period_run first,period_run second]
    exact patch_side (incoming dist (closing.resolve_left nonzero) hn)
  · intro r j hr hj
    rw [← simCorrect,← simCorrect]
    exact gap_sound ((obs r hr).2 j (Nat.lt_succ_of_le hj))

#print axioms SuperCA.Meeting.Job.checked
end Job
end SuperCA.Meeting
