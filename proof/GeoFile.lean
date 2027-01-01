-- A certificate is two lines of integer hints. Re-emit both lines from the
-- reconstructed data and separately prove the recurrence by local checks.
import GeoReplay
import Dump
set_option autoImplicit false
set_option maxHeartbeats 2600000
namespace SuperCA.Geometric
open Space Region Region.Output

def field (s : String) : Option Nat := do
  let [_,n] := s.splitOn "=" | none
  n.toNat?

def hints (cert : String) : Option Hints := do
  let ["SCG1",s,dx,dy,b,p,f,d,g,h,"geometric",_,_,_,_,_,r,_,_,_,l,n,c,_,k,_] :=
    tokens cert | none
  return ⟨← s.toNat?,⟨← dx.toInt?,← dy.toInt?⟩,← b.toInt?,← p.toNat?,← f.toNat?,
    ← d.toNat?,← g.toNat?,← h.toNat?,← field r,← field l,← field n,← field c,← field k⟩

def describe (u : Hints) (m : Model) : String :=
  let a := m.route.a
  let x := a.axis.x
  let y := a.axis.y
  let bias := (m.stride:Int) - m.gain*m.start
  let sign := if 0 ≤ bias then "+" else ""
  s!"SCG1 {m.start} {x} {y} {u.boundary} {a.tick} {m.route.cs.size} {u.detach} " ++
    s!"{m.route.lead.size} {m.route.loop.size}\n" ++
    s!"geometric base={m.start} tick={a.tick} core_phases={m.route.cs.size} " ++
    s!"packet=({a.gap*x},{a.gap*y}) ship=({a.speed*x},{a.speed*y}) " ++
    s!"rise={m.route.rise} detach={u.detach} lead={m.route.lead.size} loop={m.route.loop.size} " ++
    s!"consumed={m.route.loss} loops={m.route.turns} close={m.route.tail.size} " ++
    s!"first_interval={m.stride} factor={m.gain+1} next_R={m.gain+1}*R{sign}{bias}"

def parse (xs : Pic) (cert : String) : Option Model := do
  let u ← hints cert
  let m ← u.build xs
  guard (tokens (describe u m) == tokens cert)
  return m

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
      exact ⟨d,rfl,Dump.checked (emit_ok (Model.valid (accepted h).2.accepted) t) ok⟩

#print axioms SuperCA.Geometric.file_sound
#print axioms SuperCA.Geometric.audit_sound
end SuperCA.Geometric
