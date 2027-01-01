import ChartTiles
import TreePages
set_option autoImplicit false
set_option maxHeartbeats 2100000
namespace Region.Output
open Space

-- It is enough to check inclusion and the total weight against a proven
-- population. This is especially convenient when composing subpictures.
structure Tally (ts : List Tile) (b : Board) (n : Nat) : Prop where
  len : size ts = n
  cover : ∀ q : P, b q.x q.y = true → q ∈ cellsOf ts

theorem covers {ts : List Tile} {b : Board} {n : Nat} (a : Tally ts b n)
    (h : Population b n) : Covers ts b := by
  obtain ⟨xs,nd,len,eq⟩ := h
  have p := sufficient nd (ys := cellsOf ts)
    (fun {q} hq => a.cover _ ((eq q).mpr hq)) (by rw [length,a.len,len]; omega)
  exact ⟨nd.perm p,fun q => (eq q).trans p.mem_iff⟩

theorem tally {ts : List Tile} {b : Board} {n : Nat} (a : Covers ts b)
    (h : Population b n) : Tally ts b n :=
  ⟨population_unique (count a) h, fun q => (a.mem q).mp⟩

theorem combine {a b : List Tile} {x y : Board} {m n : Nat}
    (u : Tally a x m) (v : Tally b y n) :
    Tally (a++b) (Layer.union x y) (m+n) := by
  constructor
  · simp only [size,List.map_append,List.sum_append]
    change size a + size b = _
    rw [u.len,v.len]
  · intro q h
    rw [Layer.union,Bool.or_eq_true] at h
    rw [cellsOf,List.flatMap_append,List.mem_append]
    exact h.imp (u.cover q) (v.cover q)

def chartAt (xs : List P) (w : Spec) (r n : Nat) :=
  chart w.c n (learn w.c (Blocks.simulate xs (w.start+r)))

theorem chartAt_ok {xs ys : List P} (eq : live xs = live ys) {w : Spec}
    (h : verify ys w = true) (r n : Nat) (hr : r < w.period) :
    Covers (chartAt xs w r n) (run (live ys) (w.start+(r+n*w.period))) := by
  have a := verified h
  rw [all_future a]
  have small : 0 < w.period := by omega
  unfold chartAt tailFrame Region.frame worldKey relative dictionary ph
  simp only [Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt hr,Nat.add_mul_div_right _ _ small,
    Nat.div_eq_of_lt hr,Nat.zero_add]
  exact learned a.chart (xs := Blocks.simulate xs (w.start+r)) (ys := simulate ys (w.start+r))
    (by rw [Blocks.simCorrect,simCorrect,eq]) n

theorem leaf_ok {xs ys : List P} (eq : live xs = live ys) {w : Spec}
    (h : verify ys w = true) (zero : w.start = 0) (r n : Nat) (hr : r < w.period) :
    Tally (chartAt xs w r n) (query ys w (r+n*w.period)) ((w.coef r).eval n) := by
  have a := tally (chartAt_ok eq h r n hr) (((verify_quadratic h r hr).2 n).1)
  rw [zero,Nat.zero_add,verify_board h] at a
  exact a

def tree (r n : Nat) (xs : List P) : Mosaic.Chain → List Tile
  | .last w => chartAt xs w r n
  | .join a d b => tree r n (Layer.top d.cut xs) a ++ tree r n (Layer.rest d.cut xs) b

theorem tree_ok {xs : List P} {cs : Mosaic.Chain} {gs : List Mosaic.Guard} {p : Nat}
    (v : Mosaic.test p gs xs cs = true) (r n : Nat) (hr : r < p) :
    Tally (tree r n xs cs) (Mosaic.atPhase p r n xs cs) ((Mosaic.coef r cs).eval n) := by
  induction cs generalizing gs xs with
  | last w =>
    simp only [Mosaic.test,Mosaic.leaf,Bool.and_eq_true,beq_iff_eq] at v
    obtain ⟨⟨⟨zero,rfl⟩,ok⟩,_⟩ := v
    exact leaf_ok rfl ok zero r n hr
  | join a d b ia ib =>
    simp only [Mosaic.test,Bool.and_eq_true] at v
    rw [tree,Mosaic.atPhase,Mosaic.coef,eval_plus]
    exact combine (ia v.1.2) (ib v.2)

def translated (xs : List P) (v : P) := sparse (xs.map (fun q => add q v))

theorem translated_ok {xs ys : List P} (eq : live xs = live ys)
    (r : Nat) (v : P) : Tally (translated (Blocks.simulate xs r) v)
      (Layer.shift v (live (simulate ys r))) (simulate ys r).length := by
  have e : live (Blocks.simulate xs r) = live (simulate ys r) := by
    rw [Blocks.simCorrect,simCorrect,eq]
  constructor
  · rw [← length,translated,sparse_cells,List.length_map]
    exact Fast.size_eq (Blocks.simND _ _) (simND _ _) e
  · intro q hit
    rw [translated,sparse_cells,← live_spec,Layer.live_map,e]
    exact hit

def layers (w : Spec) (r n : Nat) (xs : List P) : List Layer.Cut → List Tile
  | [] => chartAt xs w r n
  | c::cs => translated (Blocks.simulate (Layer.top c xs) r) (scale n c.delta) ++
      layers w r n (Layer.rest c xs) cs

theorem layers_ok {xs ys : List P} (eq : live xs = live ys) {w : Spec}
    {cs : List Layer.Cut} (v : Layer.test w ys cs = true) (zero : w.start = 0)
    (r n : Nat) (hr : r < w.period) :
    Tally (layers w r n xs cs) (Layer.atPhase w r n ys cs) ((Layer.coef w r ys cs).eval n) := by
  induction cs generalizing xs ys with
  | nil => exact leaf_ok eq v zero r n hr
  | cons c cs ih =>
    simp only [Layer.test,Bool.and_eq_true] at v
    have hi : live (Layer.top c xs) = live (Layer.top c ys) := SuperCA.Paged.filtered eq _
    have lo : live (Layer.rest c xs) = live (Layer.rest c ys) := SuperCA.Paged.filtered eq _
    have plus (t : Nat) (d : Poly) : (Layer.addBase t d).eval n = t+d.eval n := by
      simp only [Poly.eval,Layer.addBase]; omega
    rw [layers,Layer.atPhase,Layer.coef,plus]
    exact combine (translated_ok hi _ _) (ih lo v.2)

#print axioms Region.Output.chartAt_ok
#print axioms Region.Output.tree_ok
#print axioms Region.Output.layers_ok
end Region.Output
