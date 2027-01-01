-- Exact TILE encoder for the feasible saturated/unsaturated cases.
import Tiles
import MosaicInput
set_option autoImplicit false
set_option maxHeartbeats 1800000
namespace Region.Output
open Space

def stamp (p a b : P) (x y e : Bool) (h : Nat) : Tile :=
  if x then
    if y then
      if e then .line (add p (scale h b)) (sub a b) h
      else .triangle p a b h
    else if e then .point (add p (scale h a)) else .line p a h
  else if y then
    if e then .point (add p (scale h b)) else .line p b h
  else .point p

theorem stamp_points (p a b : P) (x y e : Bool) (h : Nat)
    (ok : e = true → x = true ∨ y = true) :
    (stamp p a b x y e h).points =
      (coords x y e h).map fun ij => xy p a b ij.1 ij.2 := by
  cases x <;> cases y <;> cases e <;>
    simp [stamp,Tile.points,coords,row,Function.comp_def,xy,add,scale] at ok ⊢
  intro i hi
  rw [Int.natCast_sub (by omega)]
  simp only [sub]
  constructor <;> grind

def encode (c : Chart) (n : Nat) (k : Key) : Tile :=
  stamp (add k.base (scale n c.drift)) (scale (dir (ix c k.base)) c.u)
    (scale (dir (iy c k.base)) c.v) (fx c k) (fy c k) (edge k) (span0 c k + n)

theorem encoded {c : Chart} {k : Key} (hk : good c k = true) (n : Nat) :
    (encode c n k).points = (fibre c k n).map fun p => add p (scale n c.drift) := by
  have ok : edge k = true → fx c k = true ∨ fy c k = true := by
    simp only [edge,fx,fy,decide_eq_true_eq]
    exact fun h => (good_spec hk).2.2.2.resolve_left h
  rw [encode,stamp_points _ _ _ _ _ _ _ ok,fibre,domain,List.map_map]
  apply List.map_congr_left
  intro ij _
  ext <;> simp only [Function.comp_apply,xy,add,scale,place,move,offset] <;> grind

def chart (c : Chart) (n : Nat) (ks : List Key) := ks.map (encode c n)

theorem chart_cells {c : Chart} {ks : List Key} (ok : Correct c ks) (n : Nat) :
    cellsOf (chart c n ks) = located c n ks := by
  rw [cellsOf,chart,List.flatMap_map,located,decode,List.map_flatMap]
  have aux (ys : List Key) (h : ∀ k ∈ ys, good c k = true) :
      ys.flatMap (fun k => (encode c n k).points) =
      ys.flatMap (fun k => (fibre c k n).map fun p => add p (scale n c.drift)) := by
    induction ys with
    | nil => rfl
    | cons k ks ih =>
      rw [List.flatMap_cons,List.flatMap_cons,encoded (h k (by simp)),
        ih (fun q hq => h q (by simp [hq]))]
  exact aux _ ok.2

theorem chart_ok {c : Chart} (hc : valid c = true) {ks : List Key} (ok : Correct c ks) (n : Nat) :
    Covers (chart c n ks) (fun x y =>
      ks.any fun k => decide (key c n (sub ⟨x,y⟩ (scale n c.drift)) = k)) := by
  constructor
  · rw [chart_cells ok]
    exact locatedND hc ok n
  · intro p
    rw [chart_cells ok,located_spec hc ok,List.any_eq_true]
    simp only [decide_eq_true_eq]
    exact ⟨fun ⟨k,h,e⟩ => e.symm ▸ h,fun h => ⟨_,h,rfl⟩⟩

def sparse (xs : List P) := xs.map Tile.point

theorem sparse_cells (xs : List P) : cellsOf (sparse xs) = xs := by
  simp [cellsOf,sparse,List.flatMap_map,Tile.points]

theorem sparse_ok {xs : List P} (nd : xs.Nodup) : Covers (sparse xs) (live xs) := by
  exact ⟨by rw [sparse_cells]; exact nd,fun q => by rw [sparse_cells]; exact live_spec _ q⟩

theorem learned {c : Chart} (hc : valid c = true) {xs ys : List P}
    (eq : live xs = live ys) (n : Nat) :
    Covers (chart c n (learn c xs)) (fun x y =>
      (learn c ys).any fun k => decide (key c n (sub ⟨x,y⟩ (scale n c.drift)) = k)) := by
  have data := chart_ok hc (learnCorrect hc xs) n
  have e (p : P) : p ∈ xs ↔ p ∈ ys := by rw [← live_spec,eq,live_spec]
  refine ⟨data.nd,?_⟩
  intro p
  rw [← data.mem]
  simp only [List.any_eq_true,learn,mem_distinct,List.mem_map,e]

#print axioms Region.Output.chart_ok
end Region.Output
