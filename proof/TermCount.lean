import Export
import Growth
set_option autoImplicit false
set_option maxHeartbeats 1900000
namespace SuperCA.Export
open Space Region Region.Output

-- After the first cycle, only the coordinates and index bounds of terms
-- change. Record *count* is periodic even for growing rectangular products.
def Stable (f : Nat → List Tile) : Prop :=
  ∀ n : Nat, 0 < n → (f n).length = (f 1).length

theorem concat_stable {A : Type} {f : A → Nat → List Tile}
    (xs : List A) (h : ∀ q, Stable (f q)) :
    Stable fun n => xs.flatMap (fun q => f q n) := by
  intro n hn
  induction xs with
  | nil => rfl
  | cons q xs ih =>
    simp only [List.flatMap_cons,List.length_append,ih,h q n hn]

theorem box_stable (g : Band.Grid) (q : P) (x y : Strand) : Stable (box g q x y) := by
  intro n hn
  have pos (m : Nat) : n+m ≠ 0 := by omega
  have pos' (m : Nat) : 1+m ≠ 0 := by omega
  cases x <;> cases y <;> simp only [box,Output.rectangle,Strand.last,square,fringe,
    pos,pos',↓reduceIte,List.length_cons,List.length_nil,List.length_append,
    List.length_map,List.length_range] <;> omega

theorem cart_stable (g : Band.Grid) (q : P) (x y : Band.Road) :
    Stable (cart g q x y) := by
  intro n hn
  simp only [cart]
  cases source (g.tile q).1 x <;> cases source (g.tile q).2 y <;>
    first | rfl | exact box_stable g q _ _ n hn

theorem stripe_stable (m : Band.Model) (q : P) : Stable (stripe m q) := by
  intro n hn
  simp only [stripe]
  cases source (m.grid.tile q).2 m.plan.vert with
  | none => rfl
  | some a => cases a <;> simp [graded,wedge,edges]

theorem terms_stable (m : Band.Model) (q : P) : Stable (terms m q) := by
  intro n hn
  simp only [terms]
  split
  · exact cart_stable _ _ _ _ n hn
  split
  · rfl
  split
  · exact stripe_stable _ _ n hn
  · exact cart_stable _ _ _ _ n hn

theorem bent_stable (m : Bend.Scheme) (q : P) : Stable (bentTerm m q) := by
  intro n hn
  simp only [bentTerm,List.length_map]
  exact terms_stable _ _ n hn

theorem fork_stable (s : Fork.Scheme) (q : P) : Stable (forkTerm s q) := by
  intro n hn
  simp only [forkTerm]
  split
  · cases source (s.grid.tile q).1 s.plan.right <;> rfl
  · exact terms_stable _ _ n hn

theorem tree_stable (r : Nat) (xs : List P) (cs : Mosaic.Chain) :
    Stable fun n => tree r n xs cs := by
  intro n hn
  induction cs generalizing xs with
  | last c => simp [tree,chartAt,chart]
  | join a d b ia ib => simp only [tree,List.length_append,ia,ib]

theorem layers_stable (r : Nat) (xs : List P) (w : Spec) (cs : List Layer.Cut) :
    Stable fun n => layers w r n xs cs := by
  intro n hn
  induction cs generalizing xs with
  | nil => simp [layers,chartAt,chart]
  | cons c cs ih => simp only [layers,translated,sparse,List.length_append,List.length_map,ih]

theorem phaseSize (xs : List P) (r : Nat) (w : Program) :
    Stable fun n => late xs r n w := by
  cases w with
  | chart c => intro n hn; simp [late,chartAt,chart]
  | layers z => exact layers_stable _ _ _ _
  | mosaic z => exact tree_stable _ _ _
  | band w => exact concat_stable _ (terms_stable w.model)
  | family w =>
    simp only [late,family]
    cases w.model with
    | bent s => exact concat_stable _ (bent_stable s)
    | fork s => exact concat_stable _ (fork_stable s)

theorem eventuallyPeriodic {xs : List P} {w : Program} (v : Sound xs w) (t : Nat)
    (ht : start w + period w ≤ t) :
    (emit xs t w).length = (late xs ((t-start w)%period w) 1 w).length := by
  unfold emit
  rw [ite_eq_right (by omega : ¬t < start w)]
  apply phaseSize
  exact Nat.div_pos (by omega) v.pos

theorem bounded {xs : List P} {w : Program} (ok : check xs w = true) :
    ∃ k : Nat, ∀ t : Nat, (emit xs t w).length ≤ k := by
  obtain ⟨a,_,lo⟩ := Growth.bounded (fun t => (emit xs t w).length) (start w + period w)
  obtain ⟨b,_,hi⟩ := Growth.bounded (fun r => (late xs r 1 w).length) (period w)
  have v := check_sound ok
  refine ⟨a+b,fun t => ?_⟩
  by_cases ht : t < start w + period w
  · exact Nat.le_trans (lo t ht) (by omega)
  · rw [eventuallyPeriodic v t (by omega)]
    exact Nat.le_trans (hi _ (Nat.mod_lt _ v.pos)) (by omega)

#print axioms SuperCA.Export.eventuallyPeriodic
#print axioms SuperCA.Export.bounded
end SuperCA.Export
