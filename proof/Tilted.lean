-- A moving pair over a skew p90 rake factory. Build the initial points
-- directly, so no megabytes of empty rows are needed in the repository.
import Standoff
set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace Tilted
open Region Space Region.Layer SuperCA Standoff

def image (k : Nat) (p : P) : P := ⟨p.x+37,105+k-p.y⟩
theorem mirror (xs : List P) (k : Nat) :
    live (xs.map (image k)) = reflect k (live xs) := by
  funext x y
  let q : P := ⟨x-37,105+k-y⟩
  change live _ x y = live xs q.x q.y
  rw [Bool.eq_iff_iff,live_spec _ ⟨x,y⟩,live_spec _ q,List.mem_map]
  constructor
  · rintro ⟨p,h,e⟩
    have eq : p = q := by
      simp only [image,P.mk.injEq] at e
      ext <;> simp only [q] <;> omega
    exact eq ▸ h
  · intro h
    exact ⟨q,h,by ext <;> simp only [q,image] <;> omega⟩

def seed (ok : Bool) (k : Nat) : List P :=
  (((Overtake.gs.map (fun p => add p (Overtake.ahead k))) ++
     ((Overtake.ls ok).map (fun p => add p (Overtake.offset k)))).map (image k)) ++
    factory.map (fun p => add p ⟨0,200+6*k⟩)

theorem initial (ok : Bool) (k : Nat) :
    live (seed ok k) = projected (payload factory k) ok k 0 := by
  rw [seed,Overtake.joined,mirror,Overtake.joined,live_map,live_map,live_map]
  rfl

theorem failure (k t : Nat) (ht : t ≤ 113+4*k) :
    run (live (seed false k)) t = projected (payload factory k) false k t ↔ t < 113+4*k := by
  rw [Nat.mul_comm 4 k] at ht
  rw [initial,Nat.mul_comm 4 k]
  exact firstMismatch (clearPayload north k) _ ht

def good := seed true 500
def bad := seed false 500
def cert := include_str "../certificates/tilted.scj"
def rejected := include_str "../certificates/rejected/tilted-bad.scj"
def model := Layer.program cert
def program : Program := .layers model

theorem details : (Layer.readSCL cert).isSome = true ∧ start program = 1624 ∧
    period program = 180 ∧ model.w.c.u = ⟨90,0⟩ ∧ model.w.c.v = ⟨45,45⟩ ∧
    (model.cuts.filterMap (fun c => c.path.map slope)) = [0,1] := by native_decide
theorem accepts : check good program = true := by native_decide
theorem sound : Sound good program := check_sound accepts
theorem correct (t : Nat) : run (live good) t = board good t program := sound.full t
theorem grows : Growth.Quadratic (live good) := Growth.certified accepts
theorem parameters : weights good 0 program = ⟨7943,1097,90⟩ := by native_decide

theorem everyCycle (n : Nat) :
    Population (run (live good) (1624+n*180)) (7943+1097*n+90*choose2 n) := by
  have a := ((sound.growth 0 sound.pos).2 n).1
  rw [details.2.1,details.2.2.1,Nat.zero_add,parameters] at a
  exact a

theorem successor : Population (run (live good) (2^64))
    472614398501303444432857357604899968 := by
  have h : population good (2^64) program = 472614398501303444432857357604899968 := by
    native_decide
  rw [← h]
  exact sound.size _

theorem reject : (Layer.readSCL rejected).isSome = true ∧
    check bad (.layers (Layer.program rejected)) = false := by native_decide

#print axioms Tilted.failure
#print axioms Tilted.correct
#print axioms Tilted.everyCycle
#print axioms Tilted.successor
end Tilted
