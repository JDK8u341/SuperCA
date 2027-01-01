import Unified
import Extrema
set_option autoImplicit false
set_option maxHeartbeats 1300000
namespace SuperCA
open Region Space

-- A geometry carries neither cells nor growth coefficients.
inductive Geometry where
  | chart (c : Chart) (s p : Nat)
  | band (m : Band.Model) (s p : Nat)
  | family (m : Extension) (s p : Nat)
  | mosaic (cs : Mosaic.Parts Chart) (s p : Nat)
  | layers (c : Chart) (cuts : List Layer.Cut) (s p : Nat)
  deriving Inhabited, Repr

def eraseCharts : Mosaic.Chain → Mosaic.Parts Chart
  | .last w => .last w.c
  | .join w d rest => .join (eraseCharts w) d (eraseCharts rest)

def forget : Program → Geometry
  | .chart w => .chart w.c w.start w.period
  | .band w => .band w.model w.start w.period
  | .family w => .family w.model w.start w.period
  | .mosaic z => .mosaic (eraseCharts z.body) z.start z.period
  | .layers z => .layers z.w.c z.cuts z.w.start z.w.period

def rows (weigh : List P → Poly) (xs : List P) : Nat → List Poly
  | 0 => []
  | n+1 => weigh xs :: rows weigh (sparseStep xs) n

theorem rows_length (weigh : List P → Poly) (xs : List P) (n : Nat) :
    (rows weigh xs n).length = n := by
  induction n generalizing xs with
  | zero => rfl
  | succ n ih => simp only [rows,List.length_cons,ih]

def weigh (c : Chart) (xs : List P) := total c (learn c xs)

def fill (xs : List P) (p : Nat) : Mosaic.Parts Chart → Mosaic.Chain
  | .last c => .last ⟨c,0,rows (weigh c) (distinct xs) p⟩
  | .join c d rest =>
    .join (fill (Layer.top d.cut xs) p c) d
      (fill (Layer.rest d.cut xs) p rest)

theorem erase_fill (xs : List P) (p : Nat) (cs : Mosaic.Parts Chart) :
    eraseCharts (fill xs p cs) = cs := by
  induction cs generalizing xs with
  | last => rfl
  | join c d cs ihc ih => rw [fill,eraseCharts,ihc,ih]

def synthesize (xs : List P) : Geometry → Program
  | .chart c s p => .chart ⟨c,s,rows (weigh c) (simulate xs s) p⟩
  | .band m s p =>
    let root := march (distinct xs) s
    .band ⟨m,s,rows (Band.total m) (distinct root) p⟩
  | .family m s p =>
    let root := march (distinct xs) s
    .family ⟨m,s,rows (Family.Scheme.total m) (distinct root) p⟩
  | .mosaic cs s p => .mosaic ⟨s,p,fill (Blocks.simulate xs s) p cs⟩
  | .layers c cuts s p =>
    let base := Layer.core (simulate xs s) cuts
    .layers ⟨⟨c,s,rows (weigh c) (distinct base) p⟩,cuts⟩

theorem forget_synthesized (xs : List P) (g : Geometry) :
    forget (synthesize xs g) = g := by
  cases g <;> simp only [forget,synthesize,Spec.period,Band.Spec.period,Family.Spec.period,rows_length,erase_fill]

theorem chartRows {c : Chart} {xs : List P} {ks : List Key} {ps : List Poly}
    (v : loop c ks xs ps = true) : rows (weigh c) xs ps.length = ps := by
  induction ps generalizing xs with
  | nil => rfl
  | cons a ps ih =>
    rw [loop,Bool.and_eq_true] at v
    have eq := v.1
    simp only [testRow,Bool.and_eq_true,beq_iff_eq] at eq
    rw [List.length_cons,rows,ih v.2,weigh,eq.1.1]

theorem leafRecover {p : Nat} {gs : List Mosaic.Guard} {xs : List P} {w : Spec}
    (e : Mosaic.leaf p gs xs w = true) :
    (⟨w.c,0,rows (weigh w.c) (distinct xs) p⟩ : Spec) = w := by
  simp only [Mosaic.leaf,Bool.and_eq_true,beq_iff_eq] at e
  obtain ⟨⟨⟨zero,rfl⟩,h⟩,_⟩ := e
  simp only [Region.verify,Bool.and_eq_true,zero,simulate] at h
  rw [Spec.period,chartRows h.2,← zero]

theorem fillRecover {p : Nat} {gs : List Mosaic.Guard} {xs : List P} {cs : Mosaic.Chain}
    (e : Mosaic.test p gs xs cs = true) : fill xs p (eraseCharts cs) = cs := by
  induction cs generalizing gs xs with
  | last w =>
    rw [Mosaic.test] at e
    rw [eraseCharts,fill,leafRecover e]
  | join w d cs ihw ih =>
    simp only [Mosaic.test,Bool.and_eq_true] at e
    rw [eraseCharts,fill,ihw e.1.2,ih e.2]

theorem bandRows {m : Band.Model} {xs root : List P} {ps : List Poly}
    (v : Band.sweep m root xs ps = true) :
    rows (Band.total m) xs ps.length = ps := by
  induction ps generalizing xs with
  | nil => rfl
  | cons a ps ih =>
    rw [Band.sweep] at v
    split at v
    · next ok =>
      simp only [Band.validRow,Bool.and_eq_true,beq_iff_eq] at ok
      rw [List.length_cons,rows,ih v,ok.1.1.2]
    · contradiction

theorem familyRows {m : Extension} {xs root : List P} {ps : List Poly}
    (v : Family.sweep m root xs ps = true) :
    rows (Family.Scheme.total m) xs ps.length = ps := by
  induction ps generalizing xs with
  | nil => rfl
  | cons a ps ih =>
    rw [Family.sweep] at v
    split at v
    · next ok =>
      simp only [Family.validRow,Bool.and_eq_true,beq_iff_eq] at ok
      rw [List.length_cons,rows,ih v,ok.1.1.2]
    · contradiction

-- For a fixed geometry there is at most one accepted list of weights.
-- In particular an adversary cannot substitute a different polynomial.
theorem recover {xs : List P} {w : Program} (h : check xs w = true) :
    synthesize xs (forget w) = w := by
  cases w with
  | chart w =>
    change Region.verify xs w = true at h
    simp only [Region.verify,Bool.and_eq_true] at h
    simp only [synthesize,forget,Spec.period,chartRows h.2]
  | band w =>
    change Band.verify xs w = true at h
    simp only [Band.verify,Band.verifyTail,Bool.and_eq_true] at h
    simp only [synthesize,forget,Band.Spec.period,bandRows h.2]
  | family w =>
    change Family.verify xs w = true at h
    simp only [Family.verify,Family.verifyTail,Bool.and_eq_true] at h
    simp only [synthesize,forget,Family.Spec.period,familyRows h.2]
  | mosaic z =>
    change Mosaic.verify xs z = true at h
    unfold Mosaic.verify Mosaic.root at h
    simp only [synthesize,forget,fillRecover h]
  | layers z =>
    change Layer.verify xs z = true at h
    have ok := Layer.core_ok h
    simp only [Region.verify,Layer.Pack.body,Bool.and_eq_true,simulate,Layer.root] at ok
    simp only [synthesize,forget,Spec.period,chartRows ok.2]

theorem unique_weights {xs : List P} {a b : Program} (ha : check xs a = true)
    (hb : check xs b = true) (eq : forget a = forget b) : a = b :=
  (recover ha).symm.trans ((congrArg (synthesize xs) eq).trans (recover hb))

def tryOne (xs : List P) (g : Geometry) : Option Program :=
  let w := synthesize xs g
  if check xs w then some w else none

def search (xs : List P) (candidates : List Geometry) : Option Program :=
  candidates.findSome? (tryOne xs)

theorem search_result {xs : List P} {pool : List Geometry} {w : Program}
    (h : search xs pool = some w) :
    forget w ∈ pool ∧ check xs w = true := by
  obtain ⟨l,g,r,rfl,out,_⟩ := List.findSome?_eq_some_iff.mp h
  simp only [tryOne] at out
  split at out
  · next accepted =>
    cases out
    exact ⟨by simp [forget_synthesized],accepted⟩
  · contradiction

theorem search_sound {xs : List P} {pool : List Geometry} {w : Program}
    (h : search xs pool = some w) : Sound xs w := check_sound (search_result h).2

-- Relative completeness for any finite list of geometries. There is no
-- claim that heuristic discovery generates a successful geometry for every seed.
theorem search_complete (xs : List P) (pool : List Geometry) :
    search xs pool = none ↔ ∀ w : Program, forget w ∈ pool → check xs w ≠ true := by
  constructor
  · intro miss w hw accepted
    have bad := List.findSome?_eq_none_iff.mp miss _ hw
    simp only [tryOne,recover accepted,accepted] at bad
    contradiction
  · intro misses
    cases h : search xs pool with
    | none => rfl
    | some w =>
      have out := search_result h
      exact False.elim (misses w out.1 out.2)

#print axioms SuperCA.unique_weights
#print axioms SuperCA.search_sound
#print axioms SuperCA.search_complete
end SuperCA
