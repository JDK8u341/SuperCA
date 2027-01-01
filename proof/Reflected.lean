import NoFork
set_option autoImplicit false
set_option maxHeartbeats 2200000
namespace Region.Corridor
open Band Road Space Layer

def Midpoint (m : Model) (xs : List P) :=
  ∃ p ∈ xs, m.plan.cut ≤ (m.grid.tile p).1 ∧ (m.grid.tile p).1 < m.plan.cut+m.plan.a ∧
    ∃ j : Nat, ∃ z : Int, z ∈ m.plan.vert.inv j (m.grid.tile p).2

def Reflected (m : Model) (xs : List P) (o : P) :=
  ∀ n : Nat, ∀ p ∈ Band.expand m xs n, sub o p ∈ Band.expand m xs n

-- A point neither in the left half nor at any of the finitely many
-- original heights has to belong to a slab of intermediate age.
theorem between {m : Model} (hm : m.ok = true) {xs : List P} {n : Nat} {p : P}
    (mem : p ∈ Band.expand m xs n) (pos : m.plan.cut-2 ≤ (m.grid.tile p).1)
    (high : ∀ q ∈ xs, (m.grid.tile p).2 ≠ (m.grid.tile q).2) :
    Midpoint m xs := by
  obtain ⟨g,f⟩ := Bool.and_eq_true_iff.mp hm
  obtain ⟨q,hq,hit⟩ := List.mem_flatMap.mp mem
  obtain ⟨⟨i,j⟩,atT,rfl⟩ := List.mem_map.mp hit
  rw [tile_from g] at pos
  have diff := high q hq
  rw [tile_from g] at diff
  dsimp only at pos diff
  by_cases left : (m.grid.tile q).1 < m.plan.cut-2
  · have eq := (tiles_spec f n _ _ i j).mp atT
    unfold fold2 at eq
    rw [ite_eq_right (by omega)] at eq
    split at eq
    · next between =>
      obtain ⟨lo,_,_⟩ := uncolumn f n i ⟨pos,between⟩
      have := (Prod.mk.inj eq).1
      omega
    · next far =>
      have r := (right_bound f n i).mpr (by omega)
      have a := (facts f).1
      have := (Prod.mk.inj eq).1
      omega
  rw [tiles,ite_eq_right left] at atT
  split at atT
  · contradiction
  next lo =>
    split at atT
    · next hi =>
      obtain ⟨k,_,hk⟩ := List.mem_flatMap.mp atT
      obtain ⟨z,hz,_⟩ := List.mem_map.mp hk
      exact ⟨q,hq,by omega,hi,k,z,hz⟩
    · exact False.elim (diff (List.mem_singleton.mp ((mem_product _ _ _ _).mp atT).2))

theorem farY (y w B : Int) (hw : w ≠ 0) :
    ∃ k : Nat, ∀ n : Nat, k ≤ n → y+n*(-w) < -B ∨ B < y+n*(-w) := by
  by_cases low : w < 0
  · obtain ⟨k,h⟩ := eventually y (-w) B (by omega)
    exact ⟨k,fun n hn => .inr (h n hn)⟩
  · obtain ⟨k,h⟩ := eventually (-y) w B (by omega)
    refine ⟨k,fun n hn => .inl ?_⟩
    rw [Int.mul_neg]
    have := h n hn
    omega

theorem mustMiddle {m : Model} {xs : List P} {o : P} (hm : m.ok = true)
    (mirror : Reflected m xs o) (growth : 0 < (Band.total m xs).second) :
    Midpoint m xs := by
  obtain ⟨q,hq,atQ⟩ := growing growth
  obtain ⟨hg,ok⟩ := Bool.and_eq_true_iff.mp hm
  obtain ⟨_,_,_,hl,_,hy⟩ := facts ok
  rcases atQ with a|b
  · obtain ⟨v,neg,px⟩ := (leftPaths hl a.2.1).2
    obtain ⟨w₁,w₂,lt,p₁,p₂⟩ := velocities hy (x := (m.grid.tile q).2) a.2.2
    have path : ∃ w : Int, w ≠ 0 ∧ Path m.plan.vert (m.grid.tile q).2 w := by
      by_cases zero : w₁ = 0
      · exact ⟨w₂,by omega,p₂⟩
      · exact ⟨w₁,zero,p₁⟩
    obtain ⟨w,nz,py⟩ := path
    obtain ⟨B,_,bound⟩ := box (fun z => (m.grid.tile z).2) xs
    obtain ⟨kx,hx⟩ := eventually (m.grid.tile (sub o q)).1 (-v) m.plan.cut (by omega)
    obtain ⟨ky,above⟩ := farY (m.grid.tile (sub o q)).2 w B nz
    let n := kx+ky
    have big := hx n (by unfold n; omega)
    have high := above n (by unfold n; omega)
    have mem := mirror n _ (outerPoints hq a px py n)
    apply between hm mem
    · rw [reverseSlide,slide_tile hg]
      rw [Int.mul_neg] at big
      dsimp only
      omega
    · intro z hz
      rw [reverseSlide,slide_tile hg]
      rw [Int.mul_neg] at high
      have := bound z hz
      dsimp only
      omega
  · obtain ⟨v,_,_,p,_⟩ := velocities hy (x := (m.grid.tile q).2) b.2.2
    exact ⟨q,hq,b.1,b.2.1,0,_,p 0⟩

-- A nonempty transverse fibre never becomes empty at a later age.
theorem older {x : Int} {r : Road} {k : Nat} {z : Int} (h : z ∈ r.inv k x)
    (j : Nat) (hj : k ≤ j) : ∃ y : Int, y ∈ r.inv j x := by
  have pos := List.length_pos_of_mem h
  have ge := Nat.mul_le_mul_right (Band.linear x r).2 hj
  rw [len_linear] at pos
  exact List.exists_mem_of_length_pos (by rw [len_linear]; omega)

#print axioms Region.Corridor.mustMiddle
end Region.Corridor
