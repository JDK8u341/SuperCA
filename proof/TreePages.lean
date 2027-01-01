-- Compressed history for charts, overlays, and binary trees. A proof
-- of equivalence to the eager hash-table index also covers the order
-- difference between the two-by-two scanner and the sparse simulator.
import BlockPages
set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace SuperCA.Paged
open Region Space Index BlockPages Std

theorem member_eq {xs ys : List P} (eq : live xs = live ys) (p : P) :
    p ∈ xs ↔ p ∈ ys := by rw [← live_spec,eq,live_spec]

theorem filtered {xs ys : List P} (eq : live xs = live ys) (test : P → Bool) :
    live (xs.filter test) = live (ys.filter test) := by
  funext x y
  let p : P := ⟨x,y⟩
  rw [Bool.eq_iff_iff,live_spec _ p,live_spec _ p,List.mem_filter,List.mem_filter,member_eq eq]

theorem painter {xs ys : List P} (eq : live xs = live ys) (c : Chart) :
    (chartPainter c xs).value = (chartPainter c ys).value := by
  funext n x y
  rw [Bool.eq_iff_iff]
  simp only [chartPainter,HashMap.contains_iff_mem,HashMap.mem_unitOfList,
    List.contains_iff_mem,learn,mem_distinct,List.mem_map,member_eq eq]

def chart (s : Nat) (w : Spec) (xs : List P) : Phases :=
  let saved := build xs s (w.start+w.period)
  let coef := w.weights.toArray
  ⟨fun r => ((chartPainter w.c (restore saved (w.start+r))).value, get coef r)⟩

theorem chart_eq {xs ys : List P} (eq : live xs = live ys) {s : Nat} (hs : 0 < s)
    (w : Spec) (r : Nat) (hr : r < w.period) :
    chart s w xs r = Index.chartRows w (simulate ys w.start) r := by
  simp only [chart,Index.chartRows,stored ys w.start w.period r hr,restored xs s _ _ hs (show w.start+r ≤ w.start+w.period by omega)]
  rw [painter (xs := Blocks.simulate xs (w.start+r)) (ys := simulate ys (w.start+r))
    (by rw [Blocks.simCorrect,simCorrect,eq])]

def layers (s : Nat) (w : Spec) (xs : List P) : List Layer.Cut → Phases
  | [] => chart s w xs
  | c::cs =>
    let top := build (Layer.top c xs) s w.period
    let tail := layers s w (Layer.rest c xs) cs
    ⟨fun r =>
      let (b,size) := entry (restore top r)
      let (lower,growth) := tail r
      (fun n => Layer.union (Layer.shift (scale n c.delta) b) (lower n),
        Layer.addBase size growth)⟩

theorem sameFrame {xs ys : List P} (eq : live xs = live ys) {s : Nat}
    (hs : 0 < s) (period r : Nat) (hr : r < period) :
    entry (restore (build xs s period) r) = entry (simulate ys r) := by
  rw [decoded xs _ _ _ hs (by omega),entry,compact_correct]
  have e : live (simulate xs r) = live (simulate ys r) := by rw [simCorrect,simCorrect,eq]
  rw [Fast.size_eq (simND _ _) (simND _ _) e,simCorrect,eq]

theorem layers_eq {xs ys : List P} (eq : live xs = live ys) {s : Nat} (hs : 0 < s)
    (w : Spec) (cs : List Layer.Cut) (r : Nat) (hr : r < w.period) :
    layers s w xs cs r = layerRows w ys cs r := by
  induction cs generalizing xs ys with
  | nil => exact chart_eq eq hs _ _ hr
  | cons c cs ih =>
    have high : live (Layer.top c xs) = live (Layer.top c ys) := filtered eq _
    have low : live (Layer.rest c xs) = live (Layer.rest c ys) := filtered eq _
    simp only [layers,layerRows,stored _ 0 _ r hr,Nat.zero_add,ih low,
      sameFrame high hs w.period r hr]

def tree (s : Nat) (xs : List P) : Mosaic.Chain → Phases
  | .last w => chart s w xs
  | .join a d b =>
    let above := tree s (Layer.top d.cut xs) a
    let below := tree s (Layer.rest d.cut xs) b
    ⟨fun r =>
      let (high,h) := above r
      let (low,l) := below r
      (fun n => Layer.union (high n) (low n),h.plus l)⟩

theorem tree_eq {p : Nat} {gs : List Mosaic.Guard} {xs : List P} {cs : Mosaic.Chain}
    (ok : Mosaic.test p gs xs cs = true) {s : Nat} (hs : 0 < s)
    (r : Nat) (hr : r < p) : tree s xs cs r = mosaicRows xs cs r := by
  induction cs generalizing gs xs with
  | last w =>
    simp only [Mosaic.test,Mosaic.leaf,Bool.and_eq_true,beq_iff_eq] at ok
    exact chart_eq (xs := xs) rfl hs w r (by rw [ok.1.1.2]; exact hr)
  | join a w b ia ib =>
    simp only [Mosaic.test,Bool.and_eq_true] at ok
    simp only [tree,mosaicRows,ia ok.1.2,ib ok.2]

#print axioms SuperCA.Paged.tree_eq
#print axioms SuperCA.Paged.layers_eq
end SuperCA.Paged
