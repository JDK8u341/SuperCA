-- The two certificates are ordinary SCR2 / SCG1 files with a single wall
-- between them. Each is checked against its own slice of the original input.
import MixModel
set_option autoImplicit false
set_option maxHeartbeats 2400000
namespace SuperCA.Mix
open Region Space Region.Output
open Geometric (Pic)

def part (xs : Pic) (s : String) : Option Piece := do
  guard (!xs.isEmpty)
  match (tokens s).head? with
  | some "SCR2" =>
    let w ← readSCR s
    guard (w.start ≤ 10000000 && 0 < w.period && w.period ≤ 2048)
    return .chart w
  | some "SCG1" => return .clock (← Geometric.parse xs s)
  | _ => none

def parse (xs : Pic) (cert : String) : Option Model := do
  let [s,b] := (cert.replace "\r\n" "\n").splitOn "\nAND\n" | none
  let header::a := s.splitOn "\n" | none
  let ["SCU14",nx,ny,cut] := tokens header | none
  let h : P := ⟨← nx.toInt?,← ny.toInt?⟩
  let level ← cut.toInt?
  guard (0 < one h && h.x.natAbs ≤ 2048 && h.y.natAbs ≤ 2048 && level.natAbs ≤ 1000000000000)
  let wall : Mosaic.Wall := ⟨h,level,0,0⟩
  let upper ← part (Layer.top wall.cut xs) (String.intercalate "\n" a)
  let lower ← part (Layer.rest wall.cut xs) b
  return ⟨h,level,upper,lower⟩

def accept (s cert : String) : Option Model :=
  if rectangle s then (parse (cells s) cert).filter (fun m => m.check (cells s))
  else none

theorem accepted {s cert : String} {m : Model} (ok : accept s cert = some m) :
    parse (cells s) cert = some m ∧ Sound (cells s) m := by
  unfold accept at ok
  split at ok
  · cases e : parse (cells s) cert with
    | none => simp [e] at ok
    | some a =>
      rw [e,Option.filter] at ok
      split at ok
      · next checked =>
        cases ok
        exact ⟨rfl,check_sound checked⟩
      · contradiction
  · contradiction

def verifyFile (s cert : String) := (accept s cert).isSome

theorem file_sound {s cert : String} (ok : verifyFile s cert = true) :
    Sound (cells s) ((parse (cells s) cert).getD default) := by
  cases e : accept s cert with
  | none => simp [verifyFile,e] at ok
  | some m =>
    obtain ⟨eq,sound⟩ := accepted e
    rw [eq]
    exact sound

def audit (s cert doc : String) (t : Nat) :=
  match accept s cert with
  | none => false
  | some m => Dump.compareDoc (emit (cells s) t m) doc

theorem audit_sound {s cert doc : String} {t : Nat} (ok : audit s cert doc t = true) :
    ∃ d, Dump.read doc = some d ∧ Dump.Valid d (run (live (cells s)) t) := by
  unfold audit at ok
  split at ok
  · contradiction
  · next m h =>
    unfold Dump.compareDoc at ok
    cases e : Dump.read doc with
    | none => simp [e] at ok
    | some d =>
      rw [e] at ok
      exact ⟨d,rfl,Dump.checked (emit_ok (accepted h).2.accepted t) ok⟩

#print axioms SuperCA.Mix.file_sound
#print axioms SuperCA.Mix.audit_sound
end SuperCA.Mix
