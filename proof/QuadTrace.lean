-- The outer proof checks a path of whole planes, an optional return
-- to the very same plane, and the remainder from that loop entry.
import QuadDag
set_option autoImplicit false
set_option maxHeartbeats 1800000
namespace SuperCA.Quad
open Space Region

structure Root where
  d : Nat
  key : Nat
  x : Int
  y : Int
  deriving Inhabited, DecidableEq, Repr

inductive Op where
  | jump (dst : Nat) (refs : Q Nat)
  | shrink (dst : Nat)
  deriving Inhabited, Repr

structure Mark where
  root : Root
  time : Nat
  deriving Inhabited, Repr

structure Route where
  initial : Root
  before : List Op
  loop : List Op
  after : List Op
  final : Root

namespace Dag
variable (D : Dag)

def world (s : Root) := plane (D.w s.d) (D.paint s.d s.key) s.x s.y

def edge (height : Nat) (s : Root) (dst : Nat) (refs : Q Nat) : Option Mark :=
  let r := D.w s.d / 2
  let t := (D.claim s.d refs.nw).time
  let q := D.kids s.d dst
  if decide (s.d < height ∧ r+r=D.w s.d ∧ t ≤ r) &&
      four (fun i j =>
        D.needs s.d (refs.get i j) r t (corner 0 s.key i j) &&
        (D.claim s.d (refs.get i j)).dst == q.get i j)
  then some ⟨⟨s.d+1,dst,s.x-r,s.y-r⟩,t⟩
  else none

theorem edge_sound {height dst : Nat} {s : Root} {refs : Q Nat} {v : Mark}
    (old : ∀ d, d < height → D.Proven d) (h : D.edge height s dst refs = some v) :
    run (D.world s) v.time = D.world v.root := by
  simp only [edge] at h
  split at h
  · next a =>
    simp only [Bool.and_eq_true,decide_eq_true_eq,four_iff,beq_iff_eq] at a
    obtain ⟨⟨hd,half,limit⟩,checks⟩ := a
    cases h
    have result := full (q:=(D.kids s.d dst).map (D.paint s.d))
      (exact_plane (D.w s.d) (D.paint s.d s.key) s.x s.y) half limit (by
        intro i j
        rw [get_map]
        have z := D.use_claim (old _ hd) (checks i j).1
        rw [corner_map,paint_zero,(checks i j).2] at z
        exact z)
    exact result.eq
  · contradiction

def frameOK (k src dst : Nat) : Bool :=
  let q := D.kids k dst
  let p := D.kids (k+1) src
  four fun i j =>
    same (D.kids k (p.get i j)) (corner 0 (q.get i j) i j)

theorem frameOK_eq {k src dst : Nat} (h : D.frameOK k src dst = true) :
    D.paint (k+2) src =
      join (D.w k+D.w k) (surround (D.w k) ((D.kids k dst).map (D.paint k))) := by
  simp only [frameOK,four_iff,same_iff] at h
  rw [D.paint_succ (k+1),D.w_succ]
  congr 1
  apply Q.ext
  intro i j
  simp only [get_map,D.paint_succ k,h,corner_map,paint_zero,surround,get_mkAt]

def cut (s : Root) (dst : Nat) : Option Mark :=
  match s.d with
  | k+2 =>
    if D.frameOK k s.key dst then
      some ⟨⟨k+1,dst,s.x+D.w k,s.y+D.w k⟩,0⟩
    else none
  | _ => none

theorem cut_sound {s : Root} {dst : Nat} {v : Mark} (h : D.cut s dst = some v) :
    run (D.world s) v.time = D.world v.root := by
  rcases s with ⟨_|_|k,key,x,y⟩ <;> simp only [cut] at h
  · contradiction
  · contradiction
  split at h
  · next a =>
    cases h
    have r := exact_plane (D.w (k+2)) (D.paint (k+2) key) x y
    have z : Exact (D.w (k+2))
        (join (D.w k+D.w k) (surround (D.w k) ((D.kids k dst).map (D.paint k))))
        (D.world ⟨k+2,key,x,y⟩) x y := by
      rw [← D.frameOK_eq a]
      exact r
    exact (trim z).eq
  · contradiction

def execOp (height : Nat) (s : Root) : Op → Option Mark
  | .jump dst refs => D.edge height s dst refs
  | .shrink dst => D.cut s dst

theorem execOp_sound {height : Nat} {s : Root} {v : Mark} {op : Op}
    (old : ∀ d, d < height → D.Proven d) (h : D.execOp height s op = some v) :
    run (D.world s) v.time = D.world v.root := by
  cases op with
  | jump dst refs => exact D.edge_sound old (dst:=dst) (refs:=refs) h
  | shrink dst => exact D.cut_sound (dst:=dst) h

def walk (height : Nat) : List Op → Mark → Option Mark
  | [], v => some v
  | o::os, v =>
    match D.execOp height v.root o with
    | none => none
    | some w => walk height os ⟨w.root,v.time+w.time⟩

theorem walk_sound {height : Nat} {B : Board} {v w : Mark} {ops : List Op}
    (old : ∀ d, d < height → D.Proven d) (start : run B v.time = D.world v.root)
    (h : D.walk height ops v = some w) : run B w.time = D.world w.root := by
  induction ops generalizing v with
  | nil => cases h; exact start
  | cons o os ih =>
    rw [walk] at h
    split at h
    · contradiction
    · next u e =>
      apply ih _ h
      exact join_runs start (D.execOp_sound old e)

def follows (height : Nat) (p : Route) (t : Nat) : Bool :=
  match D.walk height p.before ⟨p.initial,0⟩ with
  | none => false
  | some a =>
    match D.walk height p.loop ⟨a.root,0⟩, D.walk height p.after a with
    | some b, some c =>
      decide (b.root=a.root ∧ c.root=p.final ∧ a.time ≤ t ∧
        c.time = if b.time=0 then t else a.time+(t-a.time)%b.time)
    | _, _ => false

theorem follows_sound {height : Nat} {p : Route} {t : Nat}
    (old : ∀ d, d < height → D.Proven d) (ok : D.follows height p t = true) :
    run (D.world p.initial) t = D.world p.final := by
  unfold follows at ok
  split at ok
  · contradiction
  · next a ha =>
    split at ok
    · next b c hb hc =>
      obtain ⟨sameB,sameC,le,time⟩ := of_decide_eq_true ok
      have e := D.walk_sound (B:=D.world p.initial) old rfl ha
      have l := D.walk_sound (B:=D.world a.root) old rfl hb
      have r := D.walk_sound old e hc
      rw [sameB] at l
      rw [sameC,time] at r
      split at r
      · exact r
      · next hp =>
        rw [skip (Nat.pos_of_ne_zero hp) ((join_runs e l).trans e.symm) t le]
        exact r
    · contradiction

def accept (height : Nat) (p : Route) (t : Nat) :=
  D.follows height p t && D.audit height

theorem accept_sound {height : Nat} {p : Route} {t : Nat}
    (ok : D.accept height p t = true) :
    run (D.world p.initial) t = D.world p.final :=
  D.follows_sound (D.audit_sound (Bool.and_eq_true_iff.mp ok).2) (Bool.and_eq_true_iff.mp ok).1

#print axioms SuperCA.Quad.Dag.accept_sound
end Dag
end SuperCA.Quad
