-- A stationary closed half-plane. Check a finite list of phases once,
-- then lift the confinement test to a whole branch of a composite orbit.
import GeoPool
import Mosaic
set_option autoImplicit false
set_option maxHeartbeats 2200000
namespace SuperCA.Mix
open Region Region.Layer Region.Output Space Streams Geometric

structure Fence where
  h : P
  cap : Int
  deriving Inhabited, Repr

namespace Fence
def inside (f : Fence) (p : P) := proj f.h p ≤ f.cap
def holds (f : Fence) (b : Board) := ∀ p : P, b p.x p.y = true → f.inside p
def fits (f : Fence) (xs : Pic) := xs.all fun p => decide (proj f.h p ≤ f.cap)
def confined (f : Fence) (ts : List Tile) := ∀ p ∈ cellsOf ts, f.inside p

variable {f : Fence}

theorem fits_ok {xs : Pic} (x : f.fits xs = true) (p : P) (hp : p ∈ xs) :
    f.inside p := by
  unfold inside
  exact of_decide_eq_true (List.all_eq_true.mp x p hp)

theorem emitted {b : Board} {ts : List Tile}
    (h : Covers ts b) (e : f.confined ts) : f.holds b :=
  fun p hp => e _ ((h.mem p).mp hp)

theorem lifted {p u : P} {d : Int} (hp : f.inside p)
    (hu : proj f.h u ≤ 0) (hd : 0 ≤ d) : f.inside (add p (scale d u)) := by
  have e : proj f.h (add p (scale d u)) = proj f.h p + d*proj f.h u := by
    simp only [proj,add,scale]; grind
  have := Int.mul_nonpos_of_nonneg_of_nonpos hd hu
  unfold inside at *
  omega

theorem append {xs ys : List Tile} (hx : f.confined xs) (hy : f.confined ys) :
    f.confined (xs ++ ys) := by
  intro p hp
  rw [cellsOf,List.flatMap_append,List.mem_append] at hp
  exact hp.elim (hx p) (hy p)

-- Use sorted blocks for the prefix. The horizon does not scale with
-- the size of a query time.
def sweep (f : Fence) (row : Row) (t : Nat) : Nat → Bool
  | 0 => true
  | n+1 => f.fits (Blocks.extract row t) && f.sweep (Blocks.next row) (t+1) n

def throughout (f : Fence) (xs : Pic) (len : Nat) := f.sweep (Blocks.init xs) 0 len

theorem swept {row : Row} {t len : Nat} (ok : f.sweep row t len = true) (i : Nat)
    (hi : i < len) : f.fits (Blocks.extract (Blocks.walk row i) (t+i)) = true := by
  induction len generalizing row t i with
  | zero => omega
  | succ len ih =>
    rw [sweep,Bool.and_eq_true] at ok
    cases i with
    | zero => exact ok.1
    | succ i =>
      rw [Blocks.walk,show t+i.succ = t+1+i by omega]
      exact ih ok.2 i (by omega)

theorem phase {xs : Pic} {len i : Nat}
    (ok : f.throughout xs len = true) (hi : i < len) :
    f.fits (Blocks.simulate xs i) = true := by
  have e := swept ok i hi
  rw [Nat.zero_add] at e
  exact e

theorem past {xs : Pic} {len i : Nat}
    (ok : f.throughout xs len = true) (hi : i < len) :
    f.holds (run (live xs) i) := by
  intro p hp
  rw [← Blocks.simCorrect,live_spec] at hp
  exact fits_ok (phase ok hi) p hp

theorem pointCloud {xs : Pic} {u : P} {d : Int} (e : f.fits xs = true)
    (hu : proj f.h u ≤ 0) (hd : 0 ≤ d) : f.confined (cloud xs (scale d u)) := by
  intro p hp
  rw [cloud,sparse_cells] at hp
  obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hp
  exact lifted (fits_ok e q hq) hu hd

theorem rays {xs : Pic} {u : P} {g : Int} (e : f.fits xs = true)
    (hu : proj f.h u ≤ 0) (hg : 0 ≤ g) (n : Nat) : f.confined (bars u g xs n) := by
  intro p hp
  cases n with
  | zero => simp [bars,Linear.trains,cellsOf] at hp
  | succ n =>
    simp only [bars,Linear.trains,List.flatMap_cons,List.flatMap_nil,List.append_nil,
      cellsOf,List.mem_flatMap,List.mem_map] at hp
    obtain ⟨_,⟨q,hq,rfl⟩,h⟩ := hp
    have ok := fits_ok e q hq
    unfold Linear.ray at h
    split at h
    · obtain ⟨i,_,rfl⟩ := (line_mem ..).mp h
      simpa [add,scale] using ok
    · obtain ⟨i,_,rfl⟩ := (line_mem ..).mp h
      have hit := lifted ok hu (Int.mul_nonneg (Int.natCast_nonneg i) hg)
      simpa only [add,scale,Int.mul_zero,Int.add_zero,Int.mul_assoc] using hit

end Fence
#print axioms SuperCA.Mix.Fence.past
#print axioms SuperCA.Mix.Fence.rays
end SuperCA.Mix
