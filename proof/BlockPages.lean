import Verified
import Archive
set_option autoImplicit false
set_option maxHeartbeats 1600000
namespace SuperCA.BlockPages
open Region Space Index Streams

-- Pages store sorted two-by-two tiles. All coordinates are interpreted
-- relative to the original time zero, also when restoring a partial page.
theorem walk_add (xs : Row) (a b : Nat) :
    Blocks.walk (Blocks.walk xs a) b = Blocks.walk xs (a+b) := by
  induction a generalizing xs with
  | zero => simp [Blocks.walk]
  | succ a ih => rw [Blocks.walk,ih,Nat.succ_add]; rfl

def keep (stride : Nat) (xs : Row) : Nat → List Row
  | 0 => []
  | 1 => [xs]
  | k+2 => xs :: keep stride (Blocks.walk xs stride) (k+1)

theorem keep_at (xs : Row) (stride count i : Nat) (hi : i < count) :
    (keep stride xs count)[i]? = some (Blocks.walk xs (i*stride)) := by
  induction count generalizing i xs with
  | zero => omega
  | succ n ih =>
    cases n with
    | zero => rw [show i = 0 by omega]; simp [keep,Blocks.walk]
    | succ n =>
      cases i with
      | zero => simp [keep,Blocks.walk]
      | succ i =>
        rw [keep,List.getElem?_cons_succ,ih _ _ (by omega),walk_add,Nat.succ_mul,
          Nat.add_comm stride]

structure Pages where
  stride : Nat
  saved : Array Row

def build (xs : List P) (s horizon : Nat) : Pages :=
  ⟨s,(keep s (Blocks.init xs) (horizon/s+1)).toArray⟩

def restore (d : Pages) (t : Nat) :=
  Blocks.extract (Blocks.walk (Index.get d.saved (t/d.stride)) (t%d.stride)) t

theorem restored (xs : List P) (s horizon t : Nat) (_hs : 0 < s) (ht : t ≤ horizon) :
    restore (build xs s horizon) t = Blocks.simulate xs t := by
  have hk : t/s < horizon/s + 1 := Nat.lt_succ_of_le (Nat.div_le_div_right ht)
  simp only [restore,build,Index.get,List.getElem?_toArray,keep_at _ s _ _ hk,
    Option.getD_some,walk_add,Nat.mul_comm (t/s) s,Nat.div_add_mod,Blocks.simulate]

-- The page may have a different iteration order from a sparse hash table.
-- Recover exactly the same board and exact count without sorting again.
theorem decoded (xs : List P) (s horizon t : Nat) (hs : 0 < s) (ht : t ≤ horizon) :
    entry (restore (build xs s horizon) t) = (run (live xs) t,(simulate xs t).length) := by
  have e : live (Blocks.simulate xs t) = live (simulate xs t) := by
    rw [Blocks.simCorrect,simCorrect]
  rw [restored xs s horizon t hs ht,entry,compact_correct,Blocks.simCorrect,
    Fast.size_eq (Blocks.simND _ _) (simND _ _) e]

variable {M : Type} [Family.Scheme M]
def reader (d : Pages) (w : Family.Spec M) : Ready (Nat → Frame) :=
  let coeffs := w.weights.toArray
  ⟨fun t =>
    if t < w.start then entry (restore d t) else
      let r := (t-w.start)%w.period
      let n := (t-w.start)/w.period
      let table := (compact (restore d (w.start+r))).value
      (Family.Scheme.draw w.model table n,(Index.get coeffs r).eval n)⟩

theorem reader_correct {xs : List P} {s : Nat} (hs : 0 < s)
    {w : Family.Spec M} (ok : Family.Checked (live xs) w) (t : Nat) :
    let read := reader (build xs s (w.start+w.period)) w
    run (live xs) t = (read t).1 ∧ Population (run (live xs) t) (read t).2 := by
  have hp : 0 < w.period := by
    obtain ⟨_,_,h⟩ := ok
    exact (Family.tailFacts h).pos
  have eq : reader (build xs s (w.start+w.period)) w t =
      (Family.query (live xs) w t,Family.count xs w t) := by
    simp only [reader,Family.query,Family.count]
    split
    · exact decoded xs _ _ _ hs (by omega)
    · have hr := Nat.mod_lt (t-w.start) hp
      rw [restored _ _ _ _ hs (by omega)]
      simp only [compact_correct,Blocks.simCorrect,run_add,Family.picture,
        Index.get,List.getElem?_toArray,Family.Spec.coef]
  dsimp only
  rw [eq]
  exact ⟨Family.allBoards ok t,Family.allPopulations ok t⟩

#print axioms SuperCA.BlockPages.reader_correct
end SuperCA.BlockPages
