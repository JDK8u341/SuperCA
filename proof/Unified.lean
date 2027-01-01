import LayerInput
import Extensions
import MosaicInput
set_option autoImplicit false
set_option maxHeartbeats 1400000
namespace SuperCA
open Region Space

-- Discovery is untrusted. A sequence of proposals of any supported kind
-- can come from the fast native search or an entirely different source.
inductive Program where
  | chart (w : Region.Spec)
  | band (w : Band.Spec)
  | family (w : Extension.Spec)
  | layers (w : Layer.Pack)
  | mosaic (w : Mosaic.Pack)
  deriving Inhabited, Repr

def parse (s : String) : Option Program :=
  match (tokens s).head? with
  | some "SCR2" => (readSCR s).map .chart
  | some "SCW5" => (Bend.readSCW s).map (fun w => .family (Extension.fromBend w))
  | some "SCF6" => (Fork.readSCF s).map (fun w => .family (Extension.fromFork w))
  | some "SCB3" => (Band.readSCB s).map .band
  | some "SCM7" | some "SCT8" => (Mosaic.readSCM s).map .mosaic
  | some "SCL4" | some "SCP9" | some "SCJ10" => (Layer.readSCL s).map .layers
  | _ => none

def check (xs : List P) : Program → Bool
  | .chart w => Region.verify xs w
  | .band w => Band.verify xs w
  | .family w => Family.verify xs w
  | .layers w => Layer.verify xs w
  | .mosaic w => Mosaic.verify xs w

def board (xs : List P) (t : Nat) : Program → Board
  | .chart w => Region.query xs w t
  | .band w => Band.query (live xs) w t
  | .family w => Family.query (live xs) w t
  | .layers w => Layer.query xs w t
  | .mosaic w => Mosaic.query xs w t

def population (xs : List P) (t : Nat) : Program → Nat
  | .chart w => Region.count xs w t
  | .band w => Band.count xs w t
  | .family w => Family.count xs w t
  | .layers w => Layer.count xs w t
  | .mosaic w => Mosaic.count xs w t

def start : Program → Nat
  | .chart w => w.start
  | .band w => w.start
  | .family w => w.start
  | .layers w => w.w.start
  | .mosaic w => w.start

def period : Program → Nat
  | .chart w => w.period
  | .band w => w.period
  | .family w => w.period
  | .layers w => w.body.period
  | .mosaic w => w.period

def weights (xs : List P) (r : Nat) : Program → Poly
  | .chart w => w.coef r
  | .band w => w.coef r
  | .family w => w.coef r
  | .layers w => Layer.weight xs w r
  | .mosaic w => Mosaic.weight w r

structure Sound (xs : List P) (w : Program) : Prop where
  accepted : check xs w = true
  full : ∀ t : Nat, run (live xs) t = board xs t w
  size : ∀ t : Nat, Population (run (live xs) t) (population xs t w)
  pos : 0 < period w
  growth : ∀ r : Nat, r < period w →
    0 < (weights xs r w).second ∧ ∀ n : Nat,
      Population (run (live xs) (start w + (r+n*period w))) ((weights xs r w).eval n) ∧
      (weights xs r w).eval (n+2) + (weights xs r w).eval n =
        2*(weights xs r w).eval (n+1) + (weights xs r w).second

theorem check_sound {xs : List P} {w : Program} (h : check xs w = true) : Sound xs w := by
  cases w with
  | chart c =>
    change Region.verify xs c = true at h
    exact ⟨h,Region.verify_board h,Region.verify_population h,(Region.verified h).positive,
      Region.verify_quadratic h⟩
  | band c =>
    change Band.verify xs c = true at h
    have v := Band.checked h
    have pos : 0 < c.period := by
      obtain ⟨_,_,ok⟩ := v
      exact (Band.tailFacts ok).pos
    exact ⟨h,Band.allBoards v,Band.allPopulations v,pos,Band.allQuadratic v⟩
  | family c =>
    change Family.verify xs c = true at h
    have v := Family.checked h
    have pos : 0 < c.period := by
      obtain ⟨_,_,ok⟩ := v
      exact (Family.tailFacts ok).pos
    exact ⟨h,Family.allBoards v,Family.allPopulations v,pos,Family.allQuadratic v⟩
  | mosaic c =>
    change Mosaic.verify xs c = true at h
    exact ⟨h,Mosaic.allBoards h,Mosaic.allPopulations h,(Mosaic.verified h).hp,Mosaic.allQuadratic h⟩
  | layers c =>
    change Layer.verify xs c = true at h
    exact ⟨h,Layer.allBoards h,Layer.allPopulations h,(Layer.verified h).hp,Layer.allQuadratic h⟩

def compile? (s : String) (proposals : List String) : Option Program :=
  if rectangle s then (proposals.filterMap parse).find? (check (cells s)) else none

theorem compile_sound {s : String} {proposals : List String} {w : Program}
    (h : compile? s proposals = some w) : Sound (cells s) w := by
  unfold compile? at h
  split at h
  · exact check_sound (List.find?_some h)
  · contradiction

def verifyFile (s proof : String) : Bool :=
  rectangle s && (parse proof).isSome && check (cells s) ((parse proof).getD default)

theorem file_sound {s proof : String} (h : verifyFile s proof = true) :
    Sound (cells s) ((parse proof).getD default) := by
  rw [verifyFile,Bool.and_eq_true] at h
  exact check_sound h.2

theorem atMax {xs : List P} {w : Program} (h : Sound xs w) :
    Population (run (live xs) (2^64-1)) (population xs (2^64-1) w) := h.size _

#print axioms SuperCA.compile_sound
#print axioms SuperCA.file_sound
end SuperCA
