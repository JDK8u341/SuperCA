import BandOutput
set_option autoImplicit false
set_option maxHeartbeats 2200000
namespace Region.Output
open Space

structure Affine where
  point : P → P
  vector : P → P
  shift : ∀ p a : P, ∀ i : Int, point (add p (scale i a)) =
    add (point p) (scale i (vector a))

def transform (f : Affine) : Tile → Tile
  | .point p => .point (f.point p)
  | .line p a n => .line (f.point p) (f.vector a) n
  | .triangle p a b n => .triangle (f.point p) (f.vector a) (f.vector b) n

theorem points_transform (f : Affine) (a : Tile) :
    (transform f a).points = a.points.map f.point := by
  cases a <;> simp only [transform,Tile.points,List.map_cons,List.map_nil,List.map_map]
  all_goals
    apply List.map_congr_left
    intro z _
    simp only [xy,Function.comp_apply,f.shift]

theorem transform_ok {ts : List Tile} {xs : List P} (e : Encodes ts xs) (f : Affine) :
    Encodes (ts.map (transform f)) (xs.map f.point) := by
  have eq : cellsOf (ts.map (transform f)) = (cellsOf ts).map f.point := by
    simp only [cellsOf,List.flatMap_map,points_transform,List.map_flatMap]
  constructor
  · rw [← length,eq,List.length_map,List.length_map,length,e.1]
  · rw [eq]
    exact List.map_subset _ e.2

def shear (w : Bend.Warp) (sign : Int) : Affine where
  point p := ⟨w.e.x*(p.x+sign*p.y)-w.e.y*(p.y+w.seam),
    w.e.x*(p.y+w.seam)+w.e.y*(p.x+sign*p.y)⟩
  vector a := ⟨w.e.x*(a.x+sign*a.y)-w.e.y*a.y,w.e.x*a.y+w.e.y*(a.x+sign*a.y)⟩
  shift p a i := by ext <;> simp only [add,scale] <;> grind

def bentTerm (s : Bend.Scheme) (q : P) (n : Nat) :=
  (terms s.flat q n).map (transform (shear s.warp (dir q.y)))

theorem bent_ok {s : Bend.Scheme} (ok : s.ok = true) (q : P) (n : Nat) :
    Encodes (bentTerm s q n) ((Band.points s.flat q n).map (Bend.undo s.warp)) := by
  have data := transform_ok (terms_ok s.flat q n) (shear s.warp (dir q.y))
  have eq : (Band.points s.flat q n).map (Bend.undo s.warp) =
      (Band.points s.flat q n).map (shear s.warp (dir q.y)).point := by
    apply List.map_congr_left
    intro p hp
    have hq := (Band.points_spec (Bend.flat_ok ok) _ _ _).mp hp
    have h := Band.folded (Bend.flat_ok ok) n p
    rw [hq] at h
    have side := Bend.keepSide ok n (s.flat.grid.tile p).1 (s.flat.grid.tile p).2
      (Int.natCast_nonneg _)
    change Bend.Side _ (Band.fold2 s.flat.plan n _ _).2 at side
    rw [← h] at side
    simp only [Bend.Scheme.flat,Bend.whereIs,Bend.Side] at side
    have sign : Bend.ab p.y = dir q.y*p.y := by
      unfold Bend.ab dir
      repeat' first | split | simp only [Int.neg_mul,Int.one_mul] <;> omega
    simp only [shear,Bend.undo,sign]
  rw [eq]
  exact data

def bent (s : Bend.Scheme) (xs : List P) (n : Nat) :=
  (Bend.straight s.warp xs).flatMap fun q => bentTerm s q n

theorem bend_ok {s : Bend.Scheme} (ok : s.ok = true) {xs : List P} (nd : xs.Nodup) (n : Nat) :
    Covers (bent s xs n) (Bend.draw s (live xs) n) := by
  have enc : Encodes (bent s xs n)
      ((Band.expand s.flat (Bend.straight s.warp xs) n).map (Bend.undo s.warp)) := by
    rw [Band.expand,List.map_flatMap]
    exact concat (fun q => bent_ok ok q n) _
  apply covers _ (Bend.counts ok nd n)
  refine ⟨?_,?_⟩
  · rw [enc.1,List.length_map,Band.expandLen]
    rfl
  · intro p hp
    apply enc.2
    have hw := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp ok).1).1
    refine List.mem_map.mpr ⟨Bend.turn s.warp p,?_,Bend.undo_turn hw p⟩
    rw [Band.mem_expand (Bend.flat_ok ok),← live_spec,Bend.straightCell hw]
    exact hp

#print axioms Region.Output.bend_ok
end Region.Output
