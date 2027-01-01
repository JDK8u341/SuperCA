import ForkTiles
set_option autoImplicit false
set_option maxHeartbeats 2200000
namespace SuperCA.Export
open Region Region.Output Space

def family (c : Extension) (xs : List P) (n : Nat) : List Tile :=
  match c with
  | .bent m => bent m xs n
  | .fork m => fork m xs n

theorem family_ok {c : Extension} (ok : Family.Scheme.ok c = true)
    {xs : List P} (nd : xs.Nodup) (n : Nat) :
    Covers (family c xs n) (Family.Scheme.draw c (live xs) n) := by
  cases c with
  | bent s => exact bend_ok (s := s) ok nd n
  | fork s => exact fork_ok (s := s) ok nd n

-- The runtime never enumerates a complete future board. Recompute the
-- finite source phase, then encode using the cycle number as a parameter.
def late (xs : List P) (r n : Nat) : Program → List Tile
  | .chart w => chartAt xs w r n
  | .mosaic z => tree r n (Mosaic.root xs z) z.body
  | .layers w => layers w.body r n (Blocks.simulate xs w.w.start) w.cuts
  | .band w => band w.model (Blocks.simulate xs (w.start+r)) n
  | .family w => family w.model (Blocks.simulate xs (w.start+r)) n

def emit (xs : List P) (t : Nat) (w : Program) : List Tile :=
  if t < start w then sparse (Blocks.simulate xs t) else
    let s := t-start w
    late xs (s%period w) (s/period w) w

theorem late_ok {xs : List P} {w : Program} (ok : Sound xs w)
    (r n : Nat) (hr : r < period w) :
    Covers (late xs r n w) (run (live xs) (start w + (r+n*period w))) := by
  have hp := ok.pos
  have cert := ok.accepted
  have pop := ((ok.growth r hr).2 n).1
  cases w with
  | chart w => exact chartAt_ok rfl cert r n hr
  | mosaic z =>
    have info := Mosaic.verified (xs := xs) (z := z) cert
    apply covers _ pop
    rw [start,period,run_add,← Blocks.simCorrect,← Mosaic.root,info.board r hr n]
    exact tree_ok (xs := Mosaic.root xs z) (gs := []) (cs := z.body) cert r n hr
  | layers z =>
    have info := Layer.verified (xs := xs) (z := z) cert
    apply covers _ pop
    rw [start,period,run_add,← simCorrect,← Layer.root,info.board r hr n]
    have eq : live (Blocks.simulate xs z.w.start) = live (Layer.root xs z) := by
      rw [Layer.root,Blocks.simCorrect,simCorrect]
    exact layers_ok eq (w := z.body) (cs := z.cuts) cert rfl r n hr
  | band w =>
    have v := Band.checked (seed := xs) (w := w) cert
    have h : w.model.ok = true := by obtain ⟨_,_,u⟩ := v; exact (Band.tailFacts u).good
    change r < w.period at hr
    change 0 < w.period at hp
    have a := band_ok h (Blocks.simND xs (w.start+r)) n
    rw [start,period,Band.allBoards v,Band.query,ite_eq_right (by omega),Nat.add_sub_cancel_left]
    unfold Band.decode at a
    unfold Band.picture
    simp only [Blocks.simCorrect,run_add,Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt hr,
      Nat.add_mul_div_right _ _ hp,Nat.div_eq_of_lt hr,Nat.zero_add] at a ⊢
    exact a
  | family w =>
    have v := Family.checked (seed := xs) (w := w) cert
    have h : Family.Scheme.ok w.model = true := by
      obtain ⟨_,_,u⟩ := v
      exact (Family.tailFacts u).good
    change r < w.period at hr
    change 0 < w.period at hp
    have a := family_ok h (Blocks.simND xs (w.start+r)) n
    rw [start,period,Family.allBoards v,Family.query,ite_eq_right (by omega),
      Nat.add_sub_cancel_left,Family.picture]
    rw [Blocks.simCorrect,run_add] at a
    simp only [Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt hr,Nat.add_mul_div_right _ _ hp,
      Nat.div_eq_of_lt hr,Nat.zero_add]
    exact a

theorem emit_ok {xs : List P} {w : Program} (ok : Sound xs w) (t : Nat) :
    Covers (emit xs t w) (run (live xs) t) := by
  unfold emit
  split
  · rw [← Blocks.simCorrect]
    exact sparse_ok (Blocks.simND _ _)
  · have a := late_ok ok _ ((t-start w)/period w) (Nat.mod_lt (t-start w) ok.pos)
    rw [Nat.mul_comm ((t-start w)/period w),Nat.mod_add_div,
      Nat.add_sub_of_le (by omega : start w ≤ t)] at a
    exact a

theorem exact {xs : List P} {w : Program} (ok : check xs w = true) (t : Nat) :
    Output.board (emit xs t w) = run (live xs) t ∧
    (cellsOf (emit xs t w)).Nodup ∧ size (emit xs t w) = population xs t w := by
  have h := check_sound ok
  have out := emit_ok h t
  exact ⟨drawn out,out.nd,population_unique (Output.count out) (h.size t)⟩

#print axioms SuperCA.Export.exact
end SuperCA.Export
