import BandVerify
set_option autoImplicit false
namespace Region.Band

-- Numeric SCB3 files use one line for the header, three lines for the
-- ordered roads and one triple of nonnegative integers per phase.
private def tailRoad (prev : Int) : List String → Option Road
  | [] => some (.last prev)
  | l::h::c::e::xs => do
    let v ← l.toInt?
    let w ← h.toInt?
    guard (prev == v)
    return .gap v (← c.toInt?) (← e.toInt?) (← tailRoad w xs)
  | _ => none

def parseRoad (s : String) : Option Road := do
  let f::n::xs := tokens s | none
  let fallback ← f.toInt?
  let size ← n.toNat?
  guard (4*size == xs.length)
  match xs with
  | [] => some (.last fallback)
  | v::_ => tailRoad (← v.toInt?) xs

def readSCB (s : String) : Option Spec := do
  let hdr::l::r::y::tail := s.splitOn "\n" | none
  let ["SCB3",t,p,ux,uy,vx,vy,a,x] := tokens hdr | none
  let ps ← parseWeights (tail.flatMap tokens)
  let period ← p.toNat?
  guard (period == ps.length)
  let g : Grid := ⟨⟨← ux.toInt?,← uy.toInt?⟩,⟨← vx.toInt?,← vy.toInt?⟩⟩
  let f : Plan := ⟨← a.toInt?,← x.toInt?,← parseRoad l,← parseRoad r,← parseRoad y⟩
  return ⟨⟨g,f⟩,← t.toNat?,ps⟩

def program (s : String) : Spec := (readSCB s).getD default
def accepts (s scr : String) : Bool :=
  rectangle s && (readSCB scr).isSome && verify (cells s) (program scr)

theorem accepted {s scr : String} (ok : accepts s scr = true) :
    Checked (live (cells s)) (program scr) := by
  rw [accepts,Bool.and_eq_true] at ok
  exact checked ok.2

end Region.Band
