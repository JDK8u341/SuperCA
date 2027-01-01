-- The fork changes the vertical coordinate only. The left road is
-- stationary in x, while the slab always sends a point to +infinity.
import NoBend
set_option autoImplicit false
set_option maxHeartbeats 1800000
namespace Region.Corridor
open Band Road Space Layer

theorem reverseSlide (g : Grid) (o p : P) (i j : Int) :
    sub o (g.slide p i j) = g.slide (sub o p) (-i) (-j) := by
  simp only [slide_xy]
  ext <;> simp only [sub,add,scale,Int.neg_mul] <;> omega

theorem forkBound {s : Fork.Scheme} (h : Fork.Good s) (xs : List P) :
    ∃ low : Int, ∀ n : Nat, ∀ p ∈ Fork.expand s xs n, low ≤ (s.grid.tile p).1 := by
  obtain ⟨B,_,bound⟩ := box (fun q => (s.grid.tile q).1) (Fork.straight s xs)
  refine ⟨min (-B) (s.cut-2),?_⟩
  intro n p hp
  obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hp
  simp only [Fork.embed,slide_tile h.grid,Int.add_zero]
  by_cases small : (s.grid.tile z).1 < s.cut-2
  · have root := (Band.mem_expand h.model _ _ _).mp hz
    have lo := (bound _ root).1
    change -B ≤ (s.flat.grid.tile (basePoint s.flat n z)).1 at lo
    rw [folded h.model] at lo
    simp only [Fork.Scheme.flat,Fork.Scheme.plan,fold2,small,↓reduceIte,fold,Int.mul_zero,
      Int.sub_zero] at lo
    omega
  · omega

theorem forkRay {s : Fork.Scheme} (h : Fork.Good s) {xs : List P}
    (growth : 0 < (Fork.total s xs).second) :
    ∃ p : P, ∀ n : Nat, s.grid.slide p (n*s.a) 0 ∈ Fork.expand s xs n := by
  obtain ⟨p,hp,z⟩ := growing (m := s.flat) (xs := Fork.straight s xs) growth
  rcases z with left|right
  · have e := left.2.1
    simp [Fork.Scheme.flat,Fork.Scheme.plan,Band.linear] at e
  have height : (s.grid.tile p).1 < s.cut+s.a := right.2.1
  obtain ⟨v,_,_,path,_⟩ := velocities h.vert (x := (s.grid.tile p).2) right.2.2
  have zero : (s.grid.tile p).2 ∈ s.vert.inv 0 (s.grid.tile p).2 := by
    simpa using path 0
  refine ⟨p,?_⟩
  intro n
  let q := s.grid.slide p (n*s.a) 0
  have hp' : q ∈ Band.expand s.flat (Fork.straight s xs) n := by
    have e := slabPoints (m := s.flat) hp right.1 right.2.1 n 0 (by omega)
      (z := (s.grid.tile p).2) zero
    simpa only [q,Fork.Scheme.flat,Fork.Scheme.plan,Int.natCast_zero,Int.sub_zero,Int.sub_self] using e
  refine List.mem_map.mpr ⟨q,hp',?_⟩
  have width : Fork.width s n (s.grid.tile q).1 = 0 := by
    have := h.left
    rw [Fork.width,show (s.grid.tile q).1 = (s.grid.tile p).1+n*s.a by
      simp only [q,slide_tile h.grid],show max 0 ((s.grid.tile p).1+n*s.a-s.hinge-n*s.a) = 0 by omega,
      Int.mul_zero]
  have up (y : Int) : Fork.up s.split 0 y = y := by simp [Fork.up]
  change Fork.embed s n q = q
  simp only [Fork.embed,width,up,Int.sub_self,slide_zero]

theorem noFork {b : Board} {o : P} (pair : Paired b o) (w : Fork.Spec) :
    ¬Family.Checked b w := by
  intro ok
  obtain ⟨good,_,xs,g,e⟩ := familyOrbit ok
  have h := Fork.good (s := w.model) good
  obtain ⟨low,bound⟩ := forkBound h xs
  obtain ⟨p,path⟩ := forkRay h (xs := xs) g
  obtain ⟨n,large⟩ := eventually 0 w.model.a
    ((w.model.grid.tile (sub o p)).1-low) (by have := h.slow; omega)
  have big := large n (Nat.le_refl _)
  have sym := pair_run pair (w.start+n*w.period)
  rw [e n] at sym
  have far := sym _ ((Fork.draw_spec h xs n _).mpr (path n))
  have lo := bound n _ ((Fork.draw_spec h xs n _).mp far)
  rw [reverseSlide,slide_tile h.grid] at lo
  dsimp only at lo
  omega

#print axioms Region.Corridor.noFork
end Region.Corridor
