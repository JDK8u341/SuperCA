import Paged
import MeetingIndex
import MeetingDump
import LinearIndex
import MixIndex
import Points
import Dimensions
import Window
set_option autoImplicit false
set_option maxHeartbeats 1600000
namespace SuperCA.RunIndex
open Region Space
abbrev Reader := Nat → Index.Frame

def prepare (xs : List P) (w : Program) (stride : Nat) : Index.Ready Reader :=
  Paged.read xs (stride+1) w

-- An upper estimate on the accumulated area of the light cones through
-- the first period. It is a cache policy, never an acceptance condition.
def smallIndex (s : String) (w : Program) : Bool :=
  let lines := tokens s
  let n := start w + period w
  let width := (lines.head?.getD "").length
  decide (n * (width+2*n) * (lines.length+2*n) ≤ 4194304)

@[noinline] def select (xs : List P) (w : Program) (stride : Nat) (eager : Bool) :
    Index.Ready Reader :=
  if eager then
    let cache := Index.prepare xs w
    ⟨cache.frame⟩
  else prepare xs w stride

theorem select_eq {xs : List P} {w : Program} (ok : check xs w = true)
    (stride : Nat) (eager : Bool) :
    (select xs w stride eager).value = (Index.prepare xs w).frame := by
  cases eager
  · funext t
    exact Paged.agrees (check_sound ok) (s := stride+1) (by omega) t
  · rfl

def accept (s certificate : String) (stride : Nat) : Option Reader :=
  if certificate.startsWith "SCX11" then
    if Meeting.verifyFile s certificate then
      let w := (Meeting.parse certificate).getD default
      some (Meeting.load (cells s) w stride).value
    else none
  else if certificate.startsWith "SCV12" then
    if Fleet.verifyFile s certificate then
      let w := (Fleet.parse certificate).getD default
      some (Fleet.load (cells s) w stride).value
    else none
  else if certificate.startsWith "SCE13" then
    if Linear.verifyFile s certificate then
      let w := (Linear.parse certificate).getD default
      some (Linear.load (cells s) w stride).value
    else none
  else if certificate.startsWith "SCG1" then
    match Geometric.accept s certificate with
    | some m => some (Geometric.load (cells s) m stride).value
    | none => none
  else if certificate.startsWith "SCU14" then
    match Mix.accept s certificate with
    | some m => some (Mix.load (cells s) m stride).value
    | none => none
  else if fastFile s certificate then
    let w := (parse certificate).getD default
    some (select (cells s) w stride (smallIndex s w)).value
  else none

def regionGuess (s : String) (budget : Nat) : Option Reader :=
  match Index.discover s budget with
  | some d => some d.frame
  | none =>
    if rectangle s then
      let xs := cells s
      match Meeting.Search.solve xs budget with
      | some w => some (Meeting.load xs w 255).value
      | none => none
    else none

def guess (s : String) (budget : Nat) : Option Reader :=
  if rectangle s then
    Mix.Search.choose (cells s) budget (fun _ =>
      Fleet.choose (cells s) budget (fun _ =>
        Linear.Search.choose (cells s) budget (fun _ =>
          Geometric.Search.choose (cells s) budget (fun _ => regionGuess s budget))))
  else none

def Exact (s : String) (read : Reader) : Prop :=
  ∀ t : Nat, run (live (cells s)) t = (read t).1 ∧
    Population (run (live (cells s)) t) (read t).2

theorem prepared {xs : List P} {w : Program} (ok : check xs w = true)
    (stride t : Nat) :
    run (live xs) t = (prepare xs w stride t).1 ∧
    Population (run (live xs) t) (prepare xs w stride t).2 := by
  exact Paged.correct ok (s := stride+1) (by omega) t

theorem accept_sound {s cert : String} {stride : Nat} {read : Reader}
    (h : accept s cert stride = some read) : Exact s read := by
  unfold accept at h
  split at h
  · split at h
    · next ok =>
      cases h
      exact Meeting.load_sound (Meeting.file_sound ok).accepted stride
    · contradiction
  · split at h
    · split at h
      · next ok =>
        cases h
        exact Fleet.load_sound (Fleet.file_sound ok) stride
      · contradiction
    · split at h
      · split at h
        · next ok =>
          cases h
          exact Linear.load_sound (Linear.file_sound ok) stride
        · contradiction
      · split at h
        · split at h
          · next m ok =>
            cases h
            exact Geometric.load_sound (Geometric.accepted ok).2 stride
          · contradiction
        · split at h
          · split at h
            · next m ok =>
              cases h
              exact Mix.load_sound (Mix.accepted ok).2 stride
            · contradiction
          · split at h
            · next ok =>
              cases h
              rw [fastFile,Bool.and_eq_true] at ok
              have checked := fast_sound ok.2
              rw [select_eq checked]
              exact Index.correct (check_sound checked)
            · contradiction

theorem region_sound {s : String} {budget : Nat} {read : Reader}
    (h : regionGuess s budget = some read) : Exact s read := by
  unfold regionGuess at h
  split at h
  · next d ok =>
    cases h
    exact Index.discover_sound ok
  · split at h
    · dsimp only at h
      split at h
      · next w ok =>
        cases h
        exact Meeting.load_sound (Meeting.Search.sound ok).accepted 255
      · contradiction
    · contradiction

theorem guess_sound {s : String} {budget : Nat} {read : Reader}
    (h : guess s budget = some read) : Exact s read := by
  unfold guess at h
  split at h
  · exact Mix.Search.choose_sound (fun _ k =>
      Fleet.choose_sound (fun _ e =>
        Linear.Search.choose_sound (fun _ a =>
          Geometric.Search.choose_sound (fun _ b => region_sound b) a) e) k) h
  · contradiction

theorem Exact.view {s : String} {read : Reader} (h : Exact s read)
    (t : Nat) (x y : Int) (w hgt : Nat) :
    WindowOf (window (read t).1 x y w hgt) (run (live (cells s)) t) x y w hgt := by
  rw [(h t).1]
  exact window_correct _ _ _ _ _

theorem Exact.outside {s : String} {read : Reader} (h : Exact s read) {d : Extent}
    (size : d.matches s = true) (t : Nat) (x y : Int) (off : ¬ d.inside t x y) :
    (read t).1 x y = false := by
  rw [← (h t).1]
  exact d.dead size t x y off

#print axioms SuperCA.RunIndex.Exact.outside
#print axioms SuperCA.RunIndex.Exact.view
#print axioms SuperCA.RunIndex.select_eq
#print axioms SuperCA.RunIndex.accept_sound
#print axioms SuperCA.RunIndex.guess_sound
end SuperCA.RunIndex
