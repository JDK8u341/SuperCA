import ForkPatch
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace Region.Fork
open Space Std

theorem flat_embed {s : Scheme} (h : Good s) (k : Int) (p : P) :
    flatten s k (embed s k p) = some p := by
  let x := (s.grid.tile p).1
  let y := (s.grid.tile p).2
  let z := up s.split (width s k x) y
  change flatten s k (s.grid.slide p 0 (z-y)) = _
  simp only [flatten,Band.slide_tile h.grid,Int.add_zero,← show y = (s.grid.tile p).2 from rfl,
    ← show x = (s.grid.tile p).1 from rfl,show y+(z-y)=z by omega]
  rw [show down s.split (width s k x) z = some y from down_up (widthPositive h _ _) _ _]
  simp only [Option.map_some,Band.slide_add,Int.add_zero,show z-y+(y-z)=0 by omega,Band.slide_zero]

theorem flat_spec {s : Scheme} (h : Good s) (k : Int) (p q : P) :
    flatten s k p = some q ↔ embed s k q = p := by
  constructor
  · intro e
    simp only [flatten,Option.map_eq_some_iff] at e
    obtain ⟨z,d,rfl⟩ := e
    have a := (down_spec (widthPositive h _ _)).mp d
    simp only [embed,Band.slide_tile h.grid,Int.add_zero,
      show (s.grid.tile p).2+(z-(s.grid.tile p).2)=z by omega,a,Band.slide_add,
      show z-(s.grid.tile p).2+((s.grid.tile p).2-z)=0 by omega,Band.slide_zero]
  · intro e
    subst p
    exact flat_embed h _ _

def straight (s : Scheme) (xs : List P) := xs.filterMap (flatten s 0)

theorem mem_straight {s : Scheme} (h : Good s) (xs : List P) (q : P) :
    q ∈ straight s xs ↔ embed s 0 q ∈ xs := by
  simp only [straight,List.mem_filterMap,flat_spec h]
  exact ⟨fun ⟨p,hp,e⟩ => e.symm ▸ hp,fun hp => ⟨_,hp,rfl⟩⟩

theorem straightND {s : Scheme} (h : Good s) {xs : List P} (nd : xs.Nodup) :
    (straight s xs).Nodup := by
  induction xs with
  | nil => exact List.nodup_nil
  | cons a xs ih =>
    rw [List.nodup_cons] at nd
    simp only [straight,List.filterMap_cons]
    cases e : flatten s 0 a with
    | none => exact ih nd.2
    | some q =>
      refine List.nodup_cons.mpr ⟨?_,ih nd.2⟩
      rw [← show straight s xs = xs.filterMap (flatten s 0) from rfl,mem_straight h,
        (flat_spec h _ _ _).mp e]
      exact nd.1

def expand (s : Scheme) (xs : List P) (n : Nat) :=
  (Band.expand s.flat (straight s xs) n).map (embed s n)

def total (s : Scheme) (xs : List P) := Band.total s.flat (straight s xs)

theorem expandLen (s : Scheme) (xs : List P) (n : Nat) :
    (expand s xs n).length = (total s xs).eval n := by
  rw [expand,List.length_map,Band.expandLen,total]

theorem mem_expand {s : Scheme} (h : Good s) (xs : List P) (n : Nat) (p : P) :
    p ∈ expand s xs n ↔ ∃ q, refPoint s n p = some q ∧ q ∈ xs := by
  simp only [expand,List.mem_map,Band.mem_expand h.model,mem_straight h,← flat_spec h]
  simp only [ref_eq h,Option.map_eq_some_iff]
  constructor
  · rintro ⟨q,hq,eq⟩
    exact ⟨_,⟨q,eq,rfl⟩,hq⟩
  · rintro ⟨_,⟨q,eq,rfl⟩,hq⟩
    exact ⟨q,hq,eq⟩

theorem draw_spec {s : Scheme} (h : Good s) (xs : List P) (n : Nat) (p : P) :
    draw s (live xs) n p.x p.y = true ↔ p ∈ expand s xs n := by
  rw [mem_expand h]
  change readPoint _ (refPoint s n p) = true ↔ _
  cases refPoint s n p with
  | none => simp [readPoint]
  | some q => simp [readPoint,live_spec _ q]

theorem counts {s : Scheme} (hs : s.ok = true) {xs : List P} (nd : xs.Nodup) (n : Nat) :
    Population (draw s (live xs) n) ((total s xs).eval n) := by
  have h := good hs
  refine ⟨expand s xs n,?_,expandLen s xs n,draw_spec h xs n⟩
  apply mapND _ (Band.expandND h.model (straightND h nd) _)
  intro p q e
  have eq := congrArg (flatten s n) e
  simpa only [flat_embed h,Option.some.injEq] using eq

def subsetTest (s : Scheme) (n : Nat) (xs target : List P) : Bool :=
  let table := HashMap.unitOfList target
  xs.all (fun p => (refPoint s n p).any table.contains)

theorem subset_sound {s : Scheme} (hs : s.ok = true) {n : Nat} {xs target : List P}
    (nd : xs.Nodup) (len : (total s target).eval n = xs.length)
    (test : subsetTest s n xs target = true) :
    live xs = draw s (live target) n := by
  have h := good hs
  simp only [subsetTest,List.all_eq_true,Option.any_eq_true,HashMap.contains_iff_mem,
    HashMap.mem_unitOfList,List.contains_iff_mem] at test
  have incl : xs ⊆ expand s target n := fun {p} hp => (mem_expand h _ _ p).mpr (test p hp)
  have size : (expand s target n).length ≤ xs.length := by rw [expandLen,len]; omega
  funext x y
  rw [Bool.eq_iff_iff,live_spec _ ⟨x,y⟩,sameSet nd incl size,draw_spec h _ _ ⟨x,y⟩]

#print axioms Region.Fork.counts
#print axioms Region.Fork.subset_sound
end Region.Fork
