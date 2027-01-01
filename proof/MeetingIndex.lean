-- A retained index. No table has an entry for each skipped cycle.
import MeetingFile
import BlockPages
set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace SuperCA.Meeting
open Region Space Region.Layer Index

@[noinline] def saved (xs : List P) (p : Nat) : Ready (Nat → List P) :=
  let h := Discover.observe xs p
  ⟨Discover.lookup xs h⟩

theorem saved_eq (xs : List P) (p : Nat) : (saved xs p).value = simulate xs :=
  Discover.lookup_eq _ _

-- Keep the phase tables as explicit inputs to the closure builder.
-- A bare local function could move their construction into a lookup.
@[noinline] def Job.render (x : Job) (a b stage final : Ready (Nat → List P))
    (core : Phases) : Ready (Nat → Nat → Frame) :=
  ⟨fun r n =>
    let part :=
      if n < x.m then moved (a r) x.da n ++ moved (b r) x.db n
      else if n < x.m+x.len then stage (r+(n-x.m)*x.p)
      else moved (final r) x.vel (n-(x.m+x.len))
    let visit := Index.entry (distinct part)
    let draw := core r
    (union visit.1 (draw.1 n),visit.2+draw.2.eval n)⟩

@[noinline] def Job.retain (x : Job) : Ready (Nat → Nat → Frame) :=
  let a := saved x.a x.p
  let b := saved x.b x.p
  let stage := saved x.entry (x.len*x.p)
  let final := saved x.final x.p
  let core := layerRows x.base x.body []
  x.render a b stage final core

theorem Job.Valid.retained {x : Job} (v : x.Valid) (r n : Nat) (hr : r < x.p) :
    x.retain r n =
      (union (live (x.pieces r n)) (Region.query x.body x.base (r+n*x.p)),
        (distinct (x.pieces r n)).length + (x.base.coef r).eval n) := by
  obtain ⟨board,weight⟩ := layer_row x.base x.body [] v.zero r n hr
  simp only [Job.retain,Job.render,saved_eq,Index.entry,compact_correct,live_distinct,board,weight,
    Layer.atPhase,Layer.coef,Job.pieces]

@[noinline] def reader (past : BlockPages.Pages) (start p : Nat)
    (later : Ready (Nat → Nat → Frame)) : Ready (Nat → Frame) :=
  ⟨fun t =>
    if t < start then entry (BlockPages.restore past t)
    else
      let k := t-start
      later (k%p) (k/p)⟩

@[noinline] def load (xs : List P) (w : Model) (stride : Nat) : Ready (Nat → Frame) :=
  let past := BlockPages.build xs (stride+1) w.chart.start
  let x := unpack (BlockPages.restore past w.chart.start) w
  let later := x.retain
  let p := x.p
  reader past w.chart.start p later

theorem load_eq {xs : List P} {w : Model} (ok : check xs w = true) (stride t : Nat) :
    load xs w stride t = frame xs t w := by
  have v := Job.checked (x := job xs w) ok
  have hs := Nat.zero_lt_succ stride
  have endPoint := BlockPages.restored xs (stride+1) w.chart.start w.chart.start hs (Nat.le_refl _)
  have root : unpack (Blocks.simulate xs w.chart.start) w = job xs w := rfl
  simp only [load,reader,endPoint,root,frame]
  split
  · next early =>
    rw [BlockPages.restored xs _ _ _ hs (Nat.le_of_lt early),entry,compact_correct]
  · let k := t-w.chart.start
    rw [v.retained _ _ (Nat.mod_lt _ v.hp),← splitTime v.hp k]

theorem load_sound {xs : List P} {w : Model} (ok : check xs w = true) (stride t : Nat) :
    run (live xs) t = (load xs w stride t).1 ∧
    Population (run (live xs) t) (load xs w stride t).2 := by
  rw [load_eq ok]
  exact Meeting.exact ok t

#print axioms SuperCA.Meeting.load_eq
#print axioms SuperCA.Meeting.load_sound
end SuperCA.Meeting
