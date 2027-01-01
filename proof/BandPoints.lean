import BandPoly
import Sparse
set_option autoImplicit false
set_option maxHeartbeats 1600000
namespace Region.Band
open Space

def fromTile (g : Grid) (q : P) (z : Tile) :=
  g.slide q (z.1 - (g.tile q).1) (z.2 - (g.tile q).2)

theorem tile_from {g : Grid} (hg : Region.valid g.chart = true) (q : P) (z : Tile) :
    g.tile (fromTile g q z) = z := by
  rw [fromTile,slide_tile hg]
  apply Prod.ext <;> dsimp only <;> omega

def points (m : Model) (q : P) (n : Nat) : List P :=
  let k := m.grid.tile q
  (tiles m.plan n k.1 k.2).map (fromTile m.grid q)

theorem pointsND {m : Model} (hm : m.ok = true) (q : P) (n : Nat) :
    (points m q n).Nodup := by
  rw [Model.ok,Bool.and_eq_true] at hm
  apply mapND _ (tilesND hm.2 _ _ _)
  intro a b h
  have e := congrArg m.grid.tile h
  rw [tile_from hm.1,tile_from hm.1] at e
  exact e

theorem points_spec {m : Model} (hm : m.ok = true) (q p : P) (n : Nat) :
    p ∈ points m q n ↔ basePoint m n p = q := by
  have h := hm
  rw [Model.ok,Bool.and_eq_true] at h
  simp only [points,List.mem_map]
  constructor
  · rintro ⟨⟨i,j⟩,hz,rfl⟩
    rw [tiles_spec h.2] at hz
    simp only [basePoint,tile_from h.1,hz]
    rw [fromTile,slide_add]
    dsimp only
    rw [show i-(m.grid.tile q).1+((m.grid.tile q).1-i) = 0 by omega,
        show j-(m.grid.tile q).2+((m.grid.tile q).2-j) = 0 by omega,slide_zero]
  · rintro rfl
    refine ⟨m.grid.tile p,?_,?_⟩
    · rw [tiles_spec h.2,folded hm]
    · rw [fromTile,folded hm]
      simp only [basePoint,slide_add]
      have e (a b : Int) : a-b+(b-a) = 0 := by omega
      rw [e,e,slide_zero]

theorem twice {m : Model} (hm : m.ok = true) (p : P) (n : Nat) :
    basePoint m 0 (basePoint m n p) = basePoint m n p := by
  have h := hm
  rw [Model.ok,Bool.and_eq_true] at h
  have eq := fold_normal h.2 n (m.grid.tile p).1 (m.grid.tile p).2
  change fromTile m.grid (basePoint m n p)
    (fold2 m.plan 0 (m.grid.tile (basePoint m n p)).1 (m.grid.tile (basePoint m n p)).2)
      = basePoint m n p
  rw [folded hm,eq,fromTile,folded hm,Int.sub_self,Int.sub_self,slide_zero]

def weight (m : Model) (q : P) :=
  let z := m.grid.tile q
  tilePoly m.plan z.1 z.2

def expand (m : Model) (xs : List P) (n : Nat) :=
  xs.flatMap (fun q => points m q n)

-- A tail-recursive sum, used by the executable checker.
def total (m : Model) (xs : List P) : Poly :=
  xs.foldl (fun p q => p.plus (weight m q)) ⟨0,0,0⟩

theorem expandLen (m : Model) (xs : List P) (n : Nat) :
    (expand m xs n).length = (total m xs).eval n := by
  have aux (p : Poly) :
      p.eval n + (expand m xs n).length =
        (xs.foldl (fun a q => a.plus (weight m q)) p).eval n := by
    induction xs generalizing p with
    | nil => simp [expand]
    | cons q qs ih =>
      rw [List.foldl_cons,← ih,eval_plus]
      simp only [expand,List.flatMap_cons,List.length_append,points,
        List.length_map,tilesLen,weight]
      omega
  simpa [Poly.eval,total] using aux ⟨0,0,0⟩

theorem expandND {m : Model} (hm : m.ok = true) {xs : List P} (nd : xs.Nodup) (n : Nat) :
    (expand m xs n).Nodup := by
  apply flatND _ nd (fun q _ => pointsND hm q n)
  intro q _ r _ p hq hr
  exact ((points_spec hm q p n).mp hq).symm.trans ((points_spec hm r p n).mp hr)

theorem mem_expand {m : Model} (hm : m.ok = true) (xs : List P) (n : Nat) (p : P) :
    p ∈ expand m xs n ↔ basePoint m n p ∈ xs := by
  simp only [expand,List.mem_flatMap,points_spec hm]
  constructor
  · rintro ⟨q,h,e⟩; exact e ▸ h
  · exact fun h => ⟨_,h,rfl⟩

def decode (m : Model) (xs : List P) (n : Nat) : Board := fun x y =>
  let b := basePoint m n ⟨x,y⟩
  live xs b.x b.y

theorem counts {m : Model} (hm : m.ok = true) {xs : List P} (nd : xs.Nodup) (n : Nat) :
    Population (decode m xs n) ((total m xs).eval n) := by
  refine ⟨expand m xs n,expandND hm nd _,expandLen _ _ _,?_⟩
  intro p
  rw [mem_expand hm]
  exact live_spec xs (basePoint m n p)

#print axioms Region.Band.counts
end Region.Band
