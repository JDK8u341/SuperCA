-- Typed semantics of the three affine TILE records in LIFE64 2.
-- Expansion is a specification. Evaluation of card or contains never
-- expands a nondegenerate triangle, even with arbitrary-precision times.
import Counts
set_option autoImplicit false
set_option maxHeartbeats 1800000
namespace Region.Output
open Space

inductive Tile where
  | point (origin : P)
  | line (origin step : P) (last : Nat)
  | triangle (origin a b : P) (last : Nat)
  deriving Inhabited, Repr, DecidableEq

def xy (p a b : P) (i j : Int) := add (add p (scale i a)) (scale j b)
def Tile.points : Tile → List P
  | .point p => [p]
  | .line p a n => (List.range (n+1)).map fun (i : Nat) => add p (scale i a)
  | .triangle p a b n => (tri n).map fun ij => xy p a b ij.1 ij.2

def Tile.card : Tile → Nat
  | .point _ => 1
  | .line _ _ h => h+1
  | .triangle _ _ _ h => (h+1)*(h+2)/2

theorem card_eq (t : Tile) : t.points.length = t.card := by
  cases t with
  | point => rfl
  | line => simp [Tile.points,Tile.card]
  | triangle p a b h =>
    have := triLen h
    simp only [Tile.points,Tile.card,List.length_map]
    omega

theorem line_mem (p a q : P) (h : Nat) :
    q ∈ (Tile.line p a h).points ↔ ∃ i : Nat, i ≤ h ∧ add p (scale i a) = q := by
  simp [Tile.points,Nat.lt_succ_iff]

theorem tri_mem (p a b q : P) (h : Nat) :
    q ∈ (Tile.triangle p a b h).points ↔
      ∃ i j : Nat, i+j ≤ h ∧ xy p a b i j = q := by
  simp only [Tile.points,List.mem_map,Prod.exists,mem_tri]

def Tile.contains (q : P) : Tile → Bool
  | .point p => q == p
  | .line p a h =>
    let i := if a.x ≠ 0 then (q.x-p.x)/a.x else
             if a.y ≠ 0 then (q.y-p.y)/a.y else 0
    decide (0 ≤ i ∧ i ≤ h ∧ add p (scale i a) = q)
  | .triangle p a b h =>
    let d := det a b
    if d = 0 then (Tile.triangle p a b h).points.contains q else
    let i := det (sub q p) b / d
    let j := det a (sub q p) / d
    decide (0 ≤ i ∧ 0 ≤ j ∧ i+j ≤ h ∧ xy p a b i j = q)

theorem inverse (p a b : P) (i j : Int) :
    det (sub (xy p a b i j) p) b = i * det a b ∧
    det a (sub (xy p a b i j) p) = j * det a b := by
  simp only [det,sub,xy,add,scale]
  constructor <;> grind

theorem contains_iff (q : P) (t : Tile) : t.contains q = true ↔ q ∈ t.points := by
  cases t with
  | point p => simp [Tile.contains,Tile.points]
  | line p a h =>
    rw [Tile.contains,line_mem]
    rw [decide_eq_true_eq]
    constructor
    · rintro ⟨lo,hi,eq⟩
      exact ⟨_,by exact Int.toNat_le.mpr hi,by rw [Int.toNat_of_nonneg lo]; exact eq⟩
    · rintro ⟨i,hi,rfl⟩
      have cancel (u v : Int) : u+v-u=v := by omega
      by_cases hx : a.x ≠ 0
      · simp only [ite_eq_left hx,add,scale,cancel,Int.mul_ediv_cancel _ hx]
        exact ⟨by omega,by omega,True.intro⟩
      · by_cases hy : a.y ≠ 0
        · simp only [ite_eq_right hx,ite_eq_left hy,add,scale,cancel,Int.mul_ediv_cancel _ hy]
          exact ⟨by omega,by omega,True.intro⟩
        · simp [show a.x = 0 by omega,show a.y = 0 by omega,add,scale]
  | triangle p a b h =>
    rw [Tile.contains]
    dsimp only
    split
    · exact List.contains_iff_mem
    next d =>
      rw [decide_eq_true_eq,tri_mem]
      constructor
      · rintro ⟨lo,lw,hi,eq⟩
        let i := det (sub q p) b / det a b
        let j := det a (sub q p) / det a b
        refine ⟨i.toNat,j.toNat,by unfold i j; omega,?_⟩
        rw [Int.toNat_of_nonneg lo,Int.toNat_of_nonneg lw]
        exact eq
      · rintro ⟨i,j,hij,rfl⟩
        rw [(inverse p a b _ _).1,(inverse p a b _ _).2,Int.mul_ediv_cancel _ d,
          Int.mul_ediv_cancel _ d]
        exact ⟨by omega,by omega,by omega,rfl⟩

def cellsOf (ts : List Tile) := ts.flatMap Tile.points
def size (ts : List Tile) := (ts.map Tile.card).sum
def board (ts : List Tile) : Board := fun x y => ts.any (Tile.contains ⟨x,y⟩)

theorem length (ts : List Tile) : (cellsOf ts).length = size ts := by
  simp only [cellsOf,List.length_flatMap,card_eq,size]

theorem lookup (ts : List Tile) (p : P) :
    board ts p.x p.y = true ↔ p ∈ cellsOf ts := by
  simp only [board,cellsOf,List.any_eq_true,contains_iff,List.mem_flatMap]

structure Covers (ts : List Tile) (b : Board) : Prop where
  nd : (cellsOf ts).Nodup
  mem : ∀ p : P, b p.x p.y = true ↔ p ∈ cellsOf ts

theorem drawn {ts : List Tile} {b : Board} (h : Covers ts b) : board ts = b := by
  funext x y
  rw [Bool.eq_iff_iff,lookup _ ⟨x,y⟩,h.mem ⟨x,y⟩]

theorem count {ts : List Tile} {b : Board} (h : Covers ts b) :
    Population b (size ts) := ⟨_,h.nd,length ts,h.mem⟩

theorem perm {a b : List Tile} {x : Board} (p : a.Perm b) (h : Covers a x) :
    Covers b x := by
  have hp := p.flatMap_right Tile.points
  exact ⟨h.nd.perm hp,fun q => (h.mem q).trans hp.mem_iff⟩

-- Showing that every observed point is represented and there are no
-- extra slots also certifies that no two output tiles overlap.
theorem sufficient {α : Type} [BEq α] [LawfulBEq α] {xs ys : List α} (nd : xs.Nodup)
    (sub : xs ⊆ ys) (len : ys.length ≤ xs.length) : xs.Perm ys := by
  induction xs generalizing ys with
  | nil =>
    have : ys = [] := by simpa using len
    rw [this]
  | cons q qs ih =>
    obtain ⟨absent,nodup⟩ := List.nodup_cons.mp nd
    have hit := sub (List.mem_cons_self ..)
    have incl : qs ⊆ ys.erase q := by
      intro z hz
      have ne : z ≠ q := fun eq => absent (eq ▸ hz)
      exact (List.mem_erase_of_ne ne).mpr (sub (List.mem_cons_of_mem _ hz))
    have bound : (ys.erase q).length ≤ qs.length := by
      rw [List.length_erase_of_mem hit]
      rw [List.length_cons] at len
      omega
    exact ((ih nodup incl bound).cons q).trans (List.perm_cons_erase hit).symm

#print axioms Region.Output.contains_iff
#print axioms Region.Output.sufficient
end Region.Output
