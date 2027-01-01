-- Only the initial prefix needs checkpoints. After the first return,
-- pick skips complete rounds and the remaining work is less than one tick.
import GeoFile
import BlockPages
set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace SuperCA.Geometric
open Space Region Region.Output

def reader (d : BlockPages.Pages) (m : Model) : Index.Ready (Nat → Index.Frame) :=
  ⟨fun t =>
    if t < m.start then Index.entry (BlockPages.restore d t)
    else frame [] t m⟩

def load (xs : Pic) (m : Model) (stride : Nat) :=
  reader (BlockPages.build xs (stride+1) m.start) m

theorem load_eq (xs : Pic) (m : Model) (stride t : Nat) :
    load xs m stride t = frame xs t m := by
  simp only [load,reader,frame,emit]
  split
  · next early =>
    rw [BlockPages.restored xs _ _ _ (Nat.zero_lt_succ stride) (Nat.le_of_lt early)]
    rw [Index.entry,Index.compact_correct,drawn (sparse_ok (Blocks.simND _ _)),
      ← Output.length,sparse_cells]
  · rfl

theorem load_sound {xs : Pic} {m : Model} (ok : Sound xs m) (stride t : Nat) :
    run (live xs) t = (load xs m stride t).1 ∧
    Population (run (live xs) t) (load xs m stride t).2 := by
  rw [load_eq]
  exact ⟨ok.full t,ok.size t⟩

#print axioms SuperCA.Geometric.load_sound
end SuperCA.Geometric
