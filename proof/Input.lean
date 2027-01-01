import Verify
set_option autoImplicit false
namespace Region

-- Plain rectangles and the numeric SCR2 format, read independently of C++.
def tokens (s : String) :=
  ((((s.replace "\r" " ").replace "\n" " ").replace "\t" " ").splitOn " ").filter
    (fun t => !t.isEmpty)

def cells (s : String) : List P :=
  (tokens s).zipIdx.flatMap fun (line,y) =>
    line.toList.zipIdx.filterMap fun (ch,x) =>
      if ch == 'O' || ch == '1' then some ⟨x,y⟩ else none

def rectangle (s : String) : Bool :=
  let rows := tokens s
  let width := (rows.head?.getD "").length
  0 < width && width ≤ 4096 && rows.length ≤ 4096 &&
    rows.all fun row => row.length == width &&
      row.toList.all fun ch => ch == 'O' || ch == '1' || ch == '.' || ch == '0'

def parseWeights : List String → Option (List Poly)
  | [] => some []
  | x::y::z::ns => do
    return ⟨← x.toNat?, ← y.toNat?, ← z.toNat?⟩ :: (← parseWeights ns)
  | _ => none

def readSCR (s : String) : Option Spec := do
  let "SCR2"::t::p::ox::oy::ux::uy::vx::vy::dx::dy::hx::hy::tail := tokens s | none
  let ps ← parseWeights tail
  let period ← p.toNat?
  guard (period == ps.length)
  let c : Chart := ⟨⟨← ox.toInt?, ← oy.toInt?⟩, ⟨← ux.toInt?, ← uy.toInt?⟩,
    ⟨← vx.toInt?, ← vy.toInt?⟩, ⟨← dx.toInt?, ← dy.toInt?⟩, ← hx.toInt?, ← hy.toInt?⟩
  return ⟨c, ← t.toNat?, ps⟩

def program (scr : String) := (readSCR scr).getD default
def accepts (pattern scr : String) : Bool :=
  rectangle pattern && (readSCR scr).isSome && verify (cells pattern) (program scr)

theorem accepted {s p : String} (ok : accepts s p = true) :
    verify (cells s) (program p) = true :=
  by
    rw [accepts,Bool.and_eq_true] at ok
    exact ok.2

-- If a proposal is malformed or its finite test fails, the safe result
-- is none. Failure makes no assertion about subsequent Life evolution.
def compile? (s : String) (candidates : List String) : Option Spec :=
  (candidates.find? (accepts s)).map program

theorem compile_sound {s : String} {candidates : List String} {w : Spec}
    (h : compile? s candidates = some w) (t : Nat) :
    Space.run (live (cells s)) t = query (cells s) w t ∧
    Population (Space.run (live (cells s)) t) (count (cells s) w t) := by
  unfold compile? at h
  obtain ⟨p,hp,rfl⟩ := Option.map_eq_some_iff.mp h
  have ok := accepted (List.find?_some hp)
  exact ⟨verify_board ok t,verify_population ok t⟩

#print axioms Region.compile_sound
end Region
