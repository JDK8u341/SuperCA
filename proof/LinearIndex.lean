-- Each phase is computed once in chronological order. Fleets are
-- stored in hash tables and emissions as unexpanded line templates.
import LinearFile
set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace SuperCA.Linear
open Space Region Region.Layer Fleet

@[noinline] def freeze (v : P) (as es : List Part) : Slice :=
  let head := Fleet.freeze as
  let m := mass es
  ⟨fun n =>
    let h := head n
    let rows := trains v es n
    (union (shift (scale n v) h.1) (Output.board rows),h.2+n*m)⟩

def phases (v : P) (as es : List Part) : Nat → List Slice
  | 0 => []
  | k+1 => freeze v as es :: phases v (advance as) (advance es) k

theorem at_phase (v : P) (as es : List Part) (p s r : Nat) (hr : r < p) :
    (phases v (phase s as) (phase s es) p)[r]? =
      some (freeze v (phase (s+r) as) (phase (s+r) es)) := by
  induction p generalizing s r with
  | zero => omega
  | succ p ih =>
    cases r with
    | zero => rw [phases,List.getElem?_cons_zero,Nat.add_zero]
    | succ r =>
      rw [phases,List.getElem?_cons_succ,advance_phase,advance_phase,ih _ _ (by omega)]
      rw [Nat.add_right_comm s 1 r,Nat.add_assoc]

def reader (d : BlockPages.Pages) (w : Model) : Index.Ready (Nat → Index.Frame) :=
  let cache := (phases w.drift (phase 0 w.heads) (phase 0 w.emissions) w.period).toArray
  ⟨fun t =>
    if t < w.start then Index.entry (BlockPages.restore d t)
    else
      let k := t-w.start
      (Index.get cache (k%w.period)) (k/w.period)⟩

def load (xs : List P) (w : Model) (stride : Nat) :=
  reader (BlockPages.build xs (stride+1) w.start) w

theorem load_eq {xs : List P} {w : Model} (ok : check xs w = true) (stride t : Nat) :
    load xs w stride t = frame xs t w := by
  simp only [load,reader,frame]
  split
  · next early =>
    rw [BlockPages.restored xs _ _ _ (Nat.zero_lt_succ stride) (Nat.le_of_lt early)]
  · have hr := Nat.mod_lt (t-w.start) (solution ok).pos
    simp only [Index.get,List.getElem?_toArray,at_phase _ _ _ _ _ _ hr,Nat.zero_add,
      Option.getD_some,freeze,Fleet.freeze_eq]

theorem load_sound {xs : List P} {w : Model} (ok : Sound xs w) (stride t : Nat) :
    run (live xs) t = (load xs w stride t).1 ∧
    Population (run (live xs) t) (load xs w stride t).2 := by
  rw [load_eq ok.accepted]
  exact ⟨ok.full t,ok.size t⟩

#print axioms SuperCA.Linear.load_eq
#print axioms SuperCA.Linear.load_sound
end SuperCA.Linear
