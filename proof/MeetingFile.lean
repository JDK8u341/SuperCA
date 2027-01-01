-- SCX11 format and end-to-end semantics. Parsing a candidate is not
-- evidence for it. The replay starts at the supplied time-zero cells.
import MeetingOrbit
import BlockCells
set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace SuperCA.Meeting
open Region Region.Layer Space

structure Model where
  plan : Plan
  chart : Spec
  deriving Inhabited, Repr

def box (line : String) : Option Cut := do
  let [x,y,s,t,u,v] := tokens line | none
  let lo : P := ⟨← x.toInt?,← y.toInt?⟩
  let hi : P := ⟨← s.toInt?,← t.toInt?⟩
  guard (lo.x ≤ hi.x && lo.y ≤ hi.y)
  let path : Path := ⟨lo,hi,1,⟨0,0⟩,0,false⟩
  return ⟨⟨0,0⟩,0,⟨← u.toInt?,← v.toInt?⟩,some path⟩

def parse (s : String) : Option Model := do
  let head::left::right::tail := s.splitOn "\n" | none
  let ["SCX11",n,l,hx,hy,qx,qy,vx,vy] := tokens head | none
  let w ← readSCR (String.intercalate " " tail)
  let m ← n.toNat?
  let k ← l.toNat?
  guard (0 < w.period && w.period ≤ 2048 && w.start ≤ 10000000)
  guard (0 < k && k*w.period ≤ 16384 && m*w.period ≤ 10000000)
  let h : P := ⟨← hx.toInt?,← hy.toInt?⟩
  let q : P := ⟨← qx.toInt?,← qy.toInt?⟩
  let d : P := ⟨← vx.toInt?,← vy.toInt?⟩
  return ⟨⟨m,k,h,q,d,← box left,← box right⟩,w⟩

def unpack (root : List P) (w : Model) : Job :=
  let lo := rest w.plan.first root
  ⟨w.plan,{ w.chart with start := 0 }, top w.plan.first root,top w.plan.second lo,
    rest w.plan.second lo⟩

theorem unpack_eq (root : List P) (w : Model) :
    live root = union (unpack root w).initial (live (unpack root w).body) := by
  conv =>
    lhs
    rw [cut_eq w.plan.first,cut_eq w.plan.second (rest w.plan.first root)]
  funext x y
  simp only [unpack,Job.initial,union,Bool.or_assoc]

def job (xs : List P) (w : Model) := unpack (Blocks.simulate xs w.chart.start) w

def check (xs : List P) (w : Model) : Bool := (job xs w).check

theorem initial (xs : List P) (w : Model) :
    run (live xs) w.chart.start = union (job xs w).initial (live (job xs w).body) := by
  rw [job,← Blocks.simCorrect,unpack_eq]

theorem rewind (xs : List P) (w : Model) (t : Nat) (ht : w.chart.start ≤ t) :
    run (live xs) t = run (union (job xs w).initial (live (job xs w).body)) (t-w.chart.start) := by
  rw [← initial,← run_add,Nat.add_sub_of_le ht]

def frame (xs : List P) (t : Nat) (w : Model) : Board × Nat :=
  if t < w.chart.start then
    let early := Blocks.simulate xs t
    (live early,early.length)
  else
    let x := job xs w
    let k := t-w.chart.start
    let r := k%x.p
    let n := k/x.p
    let part := x.pieces r n
    (union (live part) (Region.query x.body x.base k),
      (distinct part).length + (x.base.coef r).eval n)

def board (xs : List P) (t : Nat) (w : Model) := (frame xs t w).1
def population (xs : List P) (t : Nat) (w : Model) := (frame xs t w).2

structure Sound (xs : List P) (w : Model) : Prop where
  accepted : check xs w = true
  full : ∀ t : Nat, run (live xs) t = board xs t w
  size : ∀ t : Nat, Population (run (live xs) t) (population xs t w)

theorem exact {xs : List P} {w : Model} (ok : check xs w = true) (t : Nat) :
    run (live xs) t = board xs t w ∧ Population (run (live xs) t) (population xs t w) := by
  unfold board population frame
  by_cases h : t < w.chart.start
  · simp only [ite_eq_left h,← Blocks.simCorrect]
    exact ⟨True.intro,_,Blocks.simND _ _,rfl,live_spec _⟩
  have v := Job.checked (x := job xs w) ok
  let k := t-w.chart.start
  have hr := Nat.mod_lt k v.hp
  have e := v.full _ (k/(job xs w).p) hr
  have c := v.count _ (k/(job xs w).p) hr
  rw [← splitTime v.hp k] at e c
  simp only [ite_eq_right h,rewind xs w t (by omega)]
  exact ⟨e,c⟩

theorem check_sound {xs : List P} {w : Model} (ok : check xs w = true) : Sound xs w :=
  ⟨ok,fun t => (exact ok t).1, fun t => (exact ok t).2⟩

def verifyFile (s cert : String) :=
  rectangle s && (parse cert).isSome && check (cells s) ((parse cert).getD default)

theorem file_sound {s cert : String} (ok : verifyFile s cert = true) :
    Sound (cells s) ((parse cert).getD default) := by
  rw [verifyFile,Bool.and_eq_true] at ok
  exact check_sound ok.2

#print axioms SuperCA.Meeting.file_sound
end SuperCA.Meeting
