-- A height-indexed table of untrusted local transition claims. A lookup
-- is justified by a smaller height, never by a hash or by self-reference.
import QuadAny
set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace SuperCA.Quad
open Space

@[inline] def four (f : Bool → Bool → Bool) :=
  f false false && f true false && f false true && f true true

theorem four_iff {f : Bool → Bool → Bool} : four f = true ↔ ∀ i j, f i j = true := by
  simp [four,Bool.forall_bool,and_assoc,and_left_comm]

@[inline] def same (p q : Q Nat) :=
  p.nw == q.nw && p.ne == q.ne && p.sw == q.sw && p.se == q.se

@[simp] theorem same_iff {p q : Q Nat} : same p q = true ↔ p=q := by
  cases p
  cases q
  simp [same,and_assoc]

structure Move where
  src : Nat
  dst : Nat
  time : Nat
  up : Bool
  deriving Inhabited

structure Dag where
  side : Nat
  quantum : Nat
  base : Nat → Nat
  -- row d stores the four children of a square at depth d+1.
  row : Nat → Nat → Q Nat
  size : Nat → Nat
  claim : Nat → Nat → Move
  first : Nat → Nat → Bool → Bool → Bool → Bool → Nat
  second : Nat → Nat → Bool → Bool → Nat

namespace Dag

variable (D : Dag)

@[inline] def tile (id : Nat) := if id=0 then 0 else D.base id
@[inline] def kids (d id : Nat) := if id=0 then Q.mkAt (fun _ _ => 0) else D.row d id
def w (d : Nat) := width D.side d
def pitch := D.side+D.side
def mask := rect D.pitch D.side D.side

def paint : Nat → Nat → Block
  | 0, id => bits D.pitch (D.tile id)
  | d+1, id => join (D.w d) ((D.kids d id).map (paint d))

theorem paint_succ (d id : Nat) :
    D.paint (d+1) id = join (D.w d) ((D.kids d id).map (D.paint d)) := rfl
theorem paint_base (id : Nat) : D.paint 0 id = bits D.pitch (D.tile id) := rfl

theorem paint_zero (d : Nat) : D.paint d 0 = black := by
  induction d with
  | zero => funext i j; simp [paint,tile,bits,black]
  | succ d ih =>
    funext i j
    simp only [paint,join,get_map,kids,↓reduceIte,get_mkAt,ih,black]

theorem w_succ (d : Nat) : D.w (d+1) = D.w d+D.w d := rfl

def Valid (d : Nat) (m : Move) : Prop :=
  Law (D.w d) (offset (D.w d) m.up) m.time (D.paint (d+1) m.src) (D.paint d m.dst)
def Proven (d : Nat) : Prop := ∀ i, i < D.size d → D.Valid d (D.claim d i)

-- Check a reference to an earlier height, including the exact local
-- square, duration and offset needed by the caller.
@[inline] def needs (d i r t : Nat) (p : Q Nat) : Bool :=
  let m := D.claim d i
  decide (i < D.size d) && offset (D.w d) m.up == r && m.time == t &&
    same (D.kids d m.src) p

theorem use_claim {d i r t : Nat} {p : Q Nat} (old : D.Proven d)
    (h : D.needs d i r t p = true) :
    Law (D.w d) r t (join (D.w d) (p.map (D.paint d))) (D.paint d (D.claim d i).dst) := by
  simp only [needs,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq,same_iff] at h
  obtain ⟨⟨⟨hi,hr⟩,ht⟩,hp⟩ := h
  have a := old i hi
  unfold Valid at a
  rw [paint,hp,hr,ht] at a
  exact a

@[inline] def grid (d src : Nat) := (D.kids (d+1) src).map (D.kids d)

@[inline] def middle (d ix : Nat) (i j : Bool) : Q Nat :=
  Q.mkAt fun k l => (D.claim d (D.first (d+1) ix i j k l)).dst

def groupCheck (d ix : Nat) (m : Move) : Bool :=
  let a := early (width D.quantum d) m.time
  let c := m.time-a
  let p := D.grid d m.src
  let q := D.kids d m.dst
  four fun i j =>
    let top := D.second (d+1) ix i j
    (four fun k l =>
      D.needs d (D.first (d+1) ix i j k l) (offset (D.w d) false) a (slide p i j k l)) &&
    D.needs d top (offset (D.w d) true) c (D.middle d ix i j) &&
    (D.claim d top).dst == q.get i j

theorem group_sound {d ix : Nat} {m : Move}
    (old : D.Proven d) (h : D.groupCheck d ix m = true) : D.Valid (d+1) m := by
  let a := early (width D.quantum d) m.time
  have ha : a ≤ m.time := by unfold a early; split <;> omega
  let f := D.paint d
  let mid := fun i j => (D.middle d ix i j).map f
  let p := (D.grid d m.src).map (fun z => z.map f)
  let q := (D.kids d m.dst).map f
  simp only [groupCheck,four_iff,Bool.and_eq_true,beq_iff_eq] at h
  have one : ∀ i j k l, Law (D.w d) (offset (D.w d) false) a
      (join (D.w d) (slide p i j k l)) ((mid i j).get k l) := by
    intro i j k l
    simp only [p,slide_map,mid,middle,get_map,get_mkAt]
    exact D.use_claim old ((h i j).1.1 k l)
  have two : ∀ i j, Law (D.w d) (offset (D.w d) true) (m.time-a)
      (join (D.w d) (mid i j)) (q.get i j) := by
    intro i j
    simp only [q,get_map]
    rw [← (h i j).2]
    exact D.use_claim old (h i j).1.2
  have r := compose mid one two
  rw [Nat.add_sub_cancel' ha,← halves _ m.up] at r
  exact r

def verifyAt (cache d ix : Nat) :=
  let m := D.claim d ix
  let r := offset (D.w d) m.up
  if m.src=0 then
    m.dst == 0 && decide (m.time ≤ r ∧ m.time+r ≤ D.w d)
  else match d with
    | 0 => decide (m.time ≤ r ∧ m.time+r ≤ D.side) &&
      localStep D.side cache r m.time ((D.kids 0 m.src).map D.tile) == D.tile m.dst
    | k+1 =>
      if m.time=0 then same (slide (D.grid k m.src) false false true true) (D.kids k m.dst)
      else D.groupCheck k ix m

theorem verifyAt_sound {d i : Nat} (old : ∀ k, d=k+1 → D.Proven k)
    (h : D.verifyAt D.mask d i = true) : D.Valid d (D.claim d i) := by
  simp only [verifyAt] at h
  split at h
  · next hs =>
    simp only [Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at h
    unfold Valid
    rw [hs,h.1,paint_zero,paint_zero]
    exact blank h.2.1 h.2.2
  · cases d with
    | zero =>
      simp only [Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at h
      unfold Valid
      rw [D.paint_base (D.claim 0 i).dst,← h.2]
      exact leaf h.1.1 h.1.2 ((D.kids 0 (D.claim 0 i).src).map D.tile)
    | succ k =>
      dsimp only at h
      split at h
      · next e =>
        have eq := same_iff.mp h
        unfold Valid
        rw [e,D.paint_succ k (D.claim (k+1) i).dst,← eq,← slide_map]
        have off : offset (D.w (k+1)) (D.claim (k+1) i).up = D.w k := by
          rw [w_succ]
          cases (D.claim (k+1) i).up <;> simp [offset] <;> omega
        rw [off]
        exact crop ((D.grid k (D.claim (k+1) i).src).map (fun z => z.map (D.paint k)))
      · exact D.group_sound (old k rfl) h

-- Tail-recursive over rows, so validation does not allocate a list of
-- the indices of several million records.
@[specialize] def checkAll (f : Nat → Bool) : Nat → Bool
  | 0 => true
  | n+1 => f n && checkAll f n

theorem checkAll_iff {n : Nat} {f : Nat → Bool} :
    checkAll f n = true ↔ ∀ i, i<n → f i = true := by
  induction n with
  | zero => simp [checkAll]
  | succ n ih =>
    rw [checkAll,Bool.and_eq_true,ih]
    constructor
    · rintro ⟨a,b⟩ i h
      by_cases e : i=n
      · exact e.symm ▸ a
      · exact b i (by omega)
    · intro h
      exact ⟨h n (by omega),fun i hi => h i (by omega)⟩

def audit (height : Nat) :=
  let cache := D.mask
  checkAll (fun d => checkAll (D.verifyAt cache d) (D.size d)) height

theorem audit_sound {height : Nat} (h : D.audit height = true) :
    ∀ d, d < height → D.Proven d := by
  simp only [audit,checkAll_iff] at h
  intro d
  induction d with
  | zero =>
    intro hd i hi
    exact D.verifyAt_sound (by intros; omega) (h _ hd _ hi)
  | succ d ih =>
    intro hd i hi
    apply D.verifyAt_sound _ (h _ hd _ hi)
    intro k e
    have : d=k := by omega
    subst k
    exact ih (by omega)

#print axioms SuperCA.Quad.Dag.audit_sound
end Dag
end SuperCA.Quad
