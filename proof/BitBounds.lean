-- Natural-number bounds on the result size. The first two apply to
-- arbitrary inputs even if no recurrence is found. The last ones use
-- quadratic growth but no properties specific to an input or geometry.
import Growth
import Dimensions
set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace SuperCA.BitBounds
open Region Space

def box (w h t : Nat) : List P :=
  (List.range w).flatMap fun (i : Nat) => (List.range h).map (fun (j : Nat) => ⟨(i:Int)-t,(j:Int)-t⟩)

theorem card (w h t : Nat) : (box w h t).length = w*h := by
  induction w with
  | zero => simp [box]
  | succ w ih =>
    unfold box at ih ⊢
    rw [List.range_succ,List.flatMap_append,List.length_append,ih]
    simp [Nat.succ_mul]

theorem populationBound {d : Extent} {s : String} (valid : d.matches s = true)
    {t n : Nat} (h : Population (run (live (cells s)) t) n) :
    n ≤ (d.width+2*t)*(d.height+2*t) := by
  obtain ⟨xs,nd,rfl,eq⟩ := h
  rw [← card _ _ t]
  apply nd.length_le_of_subset
  intro p hp
  have liveP := (eq p).mpr hp
  have near : d.inside t p.x p.y := by
    apply Classical.byContradiction
    intro off
    exact Bool.noConfusion (liveP.symm.trans (d.dead valid t p.x p.y off))
  unfold Extent.inside at near
  rw [box,List.mem_flatMap]
  refine ⟨(p.x+t).toNat,List.mem_range.mpr (by omega),List.mem_map.mpr ?_⟩
  exact ⟨(p.y+t).toNat,List.mem_range.mpr (by omega),by ext <;> dsimp <;> omega⟩

-- A conservative bound from the speed of information. It does not
-- assert that a particular Life orbit ever comes close to this bound.
theorem uint64Bound {d : Extent} {s : String} (valid : d.matches s = true)
    {t n : Nat} (small : t < 2^64) (h : Population (run (live (cells s)) t) n) :
    n < 2^131 := by
  have dims := valid
  simp only [Extent.matches,Extent.allowed,Bool.and_eq_true,decide_eq_true_eq] at dims
  let side : Nat := 4096+2*(2^64-1)
  have w : d.width+2*t ≤ side := by unfold side; omega
  have y : d.height+2*t ≤ side := by unfold side; omega
  exact Nat.lt_of_le_of_lt (Nat.le_trans (populationBound valid h) (Nat.mul_le_mul w y))
    (show side*side < 2^131 by decide +kernel)

-- If the time has b+1 binary digits, the population needs 2*b + O(1)
-- binary digits. The constants depend on the certified program.
theorem doubled {a : Board} (g : Growth.Quadratic a) :
    ∃ T k : Nat, ∀ t b m : Nat, T ≤ t → k ≤ 2*b → 2^b ≤ t → t < 2^(b+1) →
      Population (run a t) m → 2^(2*b-k) ≤ m ∧ m < 2^(2*b+k+2) := by
  obtain ⟨T,L,U,_,_,bound⟩ := g
  let k := max L U
  refine ⟨T,k,?_⟩
  intro t b m ht hb lo hi pop
  obtain ⟨n,hn,lower,upper⟩ := bound t ht
  have eq := population_unique hn pop
  subst n
  have big : k < 2^k := Nat.lt_two_pow_self
  have l : L ≤ 2^k := Nat.le_trans (Nat.le_max_left L U) (Nat.le_of_lt big)
  have u : U < 2^k := Nat.lt_of_le_of_lt (Nat.le_max_right L U) big
  constructor
  · apply Nat.le_of_mul_le_mul_left (c:=2^k) _ (Nat.pow_pos (by decide))
    rw [← Nat.pow_add,show k+(2*b-k)=b+b by omega,Nat.pow_add]
    exact Nat.le_trans (Nat.mul_le_mul lo lo) (Nat.le_trans lower (Nat.mul_le_mul_right m l))
  · have tu := Nat.le_of_lt hi
    have q := Nat.le_trans upper (Nat.mul_le_mul_left U (Nat.mul_le_mul tu tu))
    have pos : 0 < 2^(b+1) := Nat.pow_pos (by decide)
    have r := Nat.mul_lt_mul_of_pos_right u (Nat.mul_pos pos pos)
    rw [← Nat.pow_add,← Nat.pow_add,show k+((b+1)+(b+1))=2*b+k+2 by omega] at r
    rw [← Nat.pow_add] at q
    exact Nat.lt_of_le_of_lt q r

theorem noFixedWidth {xs : List P} {w : Program} (ok : check xs w = true) (bits : Nat) :
    ∃ T : Nat, ∀ t : Nat, T ≤ t → 2^bits ≤ population xs t w := by
  obtain ⟨T,L,_,pos,_,bound⟩ := Growth.certified ok
  refine ⟨max T (max L (2^bits)),?_⟩
  intro t ht
  obtain ⟨m,hm,lo,_⟩ := bound t (by omega)
  rw [← population_unique hm ((check_sound ok).size t)]
  exact Nat.le_of_mul_le_mul_left
    (Nat.le_trans (Nat.mul_le_mul (by omega : L ≤ t) (by omega : 2^bits ≤ t)) lo) pos

#print axioms SuperCA.BitBounds.populationBound
#print axioms SuperCA.BitBounds.uint64Bound
#print axioms SuperCA.BitBounds.doubled
#print axioms SuperCA.BitBounds.noFixedWidth
end SuperCA.BitBounds
