import Discover
set_option autoImplicit false
set_option maxHeartbeats 1800000
namespace SuperCA.Index
open Region Space Std

-- An executable index: hash tables contain actual cells or chart keys.
-- The lookup functions close over precomputed arrays and do not run Life.
abbrev Frame := Board × Nat
abbrev Painter := Nat → Board
abbrev Phase := Painter × Poly
-- Returning a bare function allows the compiler to eta-expand through
-- precomputation. Box the closure while constructing the index so that a
-- partial application cannot postpone building tables until a cell lookup.
structure Ready (α : Type) where
  value : α
  deriving Inhabited

instance {α β : Type} : CoeFun (Ready (α → β)) (fun _ => α → β) := ⟨Ready.value⟩

abbrev Phases := Ready (Nat → Phase)

def freeze {α : Type} (xs : List P) (n : Nat) (f : List P → α) :=
  ((Discover.history xs n).map f).toArray

def get {α : Type} [Inhabited α] (a : Array α) (r : Nat) : α := a[r]?.getD default

theorem stored {α : Type} [Inhabited α] (xs : List P) (s n i : Nat) (hi : i < n)
    (f : List P → α) :
    get (freeze (simulate xs s) n f) i = f (simulate xs (s+i)) := by
  simp only [get,freeze,List.getElem?_toArray,List.getElem?_map,Discover.history_at xs s n i hi]
  rfl

@[noinline] def compact (xs : List P) : Ready Board :=
  let table := HashMap.unitOfList xs
  ⟨fun x y => table.contains ⟨x,y⟩⟩

theorem compact_correct (xs : List P) : (compact xs).value = live xs := by
  funext x y
  rw [Bool.eq_iff_iff,compact,HashMap.contains_iff_mem,HashMap.mem_unitOfList]
  rfl

def entry (xs : List P) : Frame := ((compact xs).value,xs.length)

@[noinline] def chartPainter (c : Chart) (xs : List P) : Ready Painter :=
  let table := HashMap.unitOfList (learn c xs)
  ⟨fun n x y => table.contains (key c n (sub ⟨x,y⟩ (scale n c.drift)))⟩

def chartRows (w : Spec) (root : List P) : Phases :=
  let paints := freeze root w.period (chartPainter w.c)
  let ws := w.weights.toArray
  ⟨fun r => ((get paints r).value,get ws r)⟩

theorem chart_row (w : Spec) (xs : List P) (r n : Nat) (hr : r < w.period) :
    ((chartRows w (simulate xs w.start) r).1 n =
      fun x y => dictionary (ph xs w) r (key w.c n (sub ⟨x,y⟩ (scale n w.c.drift)))) ∧
    (chartRows w (simulate xs w.start) r).2 = w.coef r := by
  constructor
  · simp only [chartRows,stored xs w.start w.period r hr]
    funext x y
    rw [Bool.eq_iff_iff]
    simp only [chartPainter,dictionary,ph,HashMap.contains_iff_mem,
      HashMap.mem_unitOfList,List.contains_iff_mem,List.any_eq_true,decide_eq_true_eq]
    constructor
    · exact fun e => ⟨_,e,rfl⟩
    · rintro ⟨k,h,e⟩; exact e ▸ h
  · simp only [chartRows,get,List.getElem?_toArray,Spec.coef]

@[noinline] def bandPainter (m : Band.Model) (xs : List P) : Ready Painter :=
  let table := (compact xs).value
  ⟨fun n x y =>
    let q := Band.basePoint m n ⟨x,y⟩
    table q.x q.y⟩

def bandRows (w : Band.Spec) (root : List P) : Phases :=
  let paints := freeze root w.period (bandPainter w.model)
  let ws := w.weights.toArray
  ⟨fun r => ((get paints r).value,get ws r)⟩

theorem band_row (w : Band.Spec) (xs : List P) (r n : Nat) (hr : r < w.period) :
    ((bandRows w (simulate xs w.start) r).1 n = fun x y =>
      let q := Band.basePoint w.model n ⟨x,y⟩
      run (run (live xs) w.start) r q.x q.y) ∧
    (bandRows w (simulate xs w.start) r).2 = w.coef r := by
  constructor
  · simp only [bandRows,stored xs w.start w.period r hr,bandPainter,
      compact_correct,simCorrect,run_add]
  · simp only [bandRows,get,List.getElem?_toArray,Band.Spec.coef]

@[noinline] def familyPainter (m : Extension) (xs : List P) : Ready Painter :=
  let table := (compact xs).value
  ⟨Family.Scheme.draw m table⟩

def familyRows (w : Extension.Spec) (root : List P) : Phases :=
  let paints := freeze root w.period (familyPainter w.model)
  let ws := w.weights.toArray
  ⟨fun r => ((get paints r).value,get ws r)⟩

theorem family_row (w : Extension.Spec) (xs : List P) (r n : Nat) (hr : r < w.period) :
    (familyRows w (simulate xs w.start) r).1 n = Family.Scheme.draw w.model (run (run (live xs) w.start) r) n ∧
    (familyRows w (simulate xs w.start) r).2 = w.coef r := by
  constructor
  · simp only [familyRows,stored xs w.start w.period r hr,familyPainter,
      compact_correct,simCorrect,run_add]
  · simp only [familyRows,get,List.getElem?_toArray,Family.Spec.coef]

-- Keep the recursive call outside the lookup closure. Without this
-- boundary the compiler can sink the recursive application into each
-- lookup even when the resulting closure has a non-function wrapper.
@[noinline] def stack (delta : P) (top : Nat → Frame) (tail : Phases) : Phases :=
  ⟨fun r =>
    let (b,size) := top r
    let (lower,growth) := tail r
    (fun n => Layer.union (Layer.shift (scale n delta) b) (lower n),
      Layer.addBase size growth)⟩

@[noinline] def combine (top tail : Phases) : Phases :=
  ⟨fun r =>
    let (a,i) := top r
    let (b,j) := tail r
    (fun n => Layer.union (a n) (b n),i.plus j)⟩

def layerRows (w : Spec) (xs : List P) : List Layer.Cut → Phases
  | [] => chartRows w (simulate xs w.start)
  | c::cs =>
    let top := freeze (simulate (Layer.top c xs) 0) w.period entry
    let tail := layerRows w (Layer.rest c xs) cs
    stack c.delta (get top) tail

theorem layer_row (w : Spec) (xs : List P) (cs : List Layer.Cut) (start : w.start = 0)
    (r n : Nat) (hr : r < w.period) :
    (layerRows w xs cs r).1 n = Layer.atPhase w r n xs cs ∧
    (layerRows w xs cs r).2 = Layer.coef w r xs cs := by
  induction cs generalizing xs with
  | nil =>
    have hp : 0 < w.period := by omega
    obtain ⟨a,b⟩ := chart_row w xs r n hr
    rw [layerRows,Layer.atPhase,Layer.coef,a,b]
    refine ⟨?_,rfl⟩
    rw [Region.query,start,ite_eq_right (Nat.not_lt_zero _),Nat.sub_zero]
    funext x y
    simp only [tailFrame,frame,worldKey,relative,Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt hr,
      Nat.add_mul_div_right _ _ hp,Nat.div_eq_of_lt hr,Nat.zero_add]
  | cons c cs ih =>
    obtain ⟨a,b⟩ := ih (Layer.rest c xs)
    simp only [layerRows,stack,Layer.atPhase,Layer.coef,stored _ 0 _ r hr,Nat.zero_add,
      entry,compact_correct,a,b,and_self]

def mosaicRows (xs : List P) : Mosaic.Chain → Phases
  | .last w => chartRows w (simulate xs w.start)
  | .join w d cs =>
    let top := mosaicRows (Layer.top d.cut xs) w
    let tail := mosaicRows (Layer.rest d.cut xs) cs
    combine top tail

theorem singleRow {p : Nat} {gs : List Mosaic.Guard} {xs : List P} {w : Spec}
    (h : Mosaic.leaf p gs xs w = true) (r n : Nat) (hr : r < p) :
    (chartRows w (simulate xs w.start) r).1 n = query xs w (r+n*p) ∧ (chartRows w (simulate xs w.start) r).2 = w.coef r := by
  simp only [Mosaic.leaf,Bool.and_eq_true,beq_iff_eq] at h
  obtain ⟨⟨⟨start,rfl⟩,_⟩,_⟩ := h
  exact layer_row w xs [] start r n hr

theorem mosaic_row {p : Nat} {gs : List Mosaic.Guard} {xs : List P} {cs : Mosaic.Chain}
    (h : Mosaic.test p gs xs cs = true) (r n : Nat) (hr : r < p) :
    (mosaicRows xs cs r).1 n = Mosaic.atPhase p r n xs cs ∧
    (mosaicRows xs cs r).2 = Mosaic.coef r cs := by
  induction cs generalizing xs gs with
  | last w => exact singleRow (w := w) (gs := gs) (xs := xs) h r n hr
  | join w d cs ihw ih =>
    simp only [Mosaic.test,Bool.and_eq_true] at h
    obtain ⟨a,b⟩ := ihw h.1.2
    obtain ⟨c,e⟩ := ih h.2
    simp only [mosaicRows,combine,Mosaic.atPhase,Mosaic.coef,a,b,c,e,and_self]

#print axioms SuperCA.Index.mosaic_row
#print axioms SuperCA.Index.layer_row
end SuperCA.Index
