-- Guard every local component throughout a complete tick. The position of
-- a detached ship is expressed in world coordinates, even while the tip is
-- stored relative to the moving end of a train.
import MixFence
set_option autoImplicit false
set_option maxHeartbeats 2500000
namespace SuperCA.Mix.Fence
open Region Region.Layer Region.Output Space Geometric

def vehicle (f : Fence) (a : Engine) :=
  proj f.h a.axis ≤ 0 && f.throughout a.ship a.tick && f.throughout a.word a.tick

def secure (f : Fence) (a : Engine) (l : Layout) :=
  f.throughout l.core a.tick = true ∧ f.throughout l.tip a.tick = true ∧
  ∀ d, l.position = some d → 0 ≤ d

def templates (f : Fence) (w : Route) :=
  f.vehicle w.a &&
  (List.range w.cs.size).all (fun i => f.throughout (Index.get w.cs i) w.a.tick) &&
  (List.range w.lead.size).all (fun i => f.throughout (Index.get w.lead i).tip w.a.tick) &&
  (List.range w.loop.size).all (fun i => f.throughout (Index.get w.loop i).tip w.a.tick) &&
  (List.range w.tail.size).all (fun i => f.throughout (Index.get w.tail i) w.a.tick)

variable {f : Fence} {a : Engine} {w : Route}

theorem clear (f : Fence) (len : Nat) : f.throughout [] len = true := by
  have aux (j : Nat) : f.sweep [] j len = true := by
    induction len generalizing j with
    | zero => rfl
    | succ n ih =>
      rw [sweep,show Blocks.next [] = [] by simp [Blocks.next,Streams.combine,Streams.weave],
        show Blocks.extract [] j = [] by rfl,ih]
      rfl
  have d : distinct ([] : List P) = [] := by
    rw [List.eq_nil_iff_forall_not_mem]
    simp [mem_distinct]
  rw [throughout,show Blocks.init [] = [] by simp [Blocks.init,Blocks.keys,d]]
  exact aux 0

theorem layout {l : Layout} (law : a.Law) (v : f.vehicle a = true)
    (s : f.secure a l) {r : Nat} (hr : r < a.tick) :
    f.confined (l.emit a r) := by
  simp only [vehicle,Bool.and_eq_true,decide_eq_true_eq] at v
  have h := v.1.1
  have g : 0 ≤ a.gap := Int.le_trans (Int.le_of_lt law.slow) (Int.le_of_lt law.faster)
  apply append
  · cases z : l.position with
    | none => simp [craft,confined,cellsOf]
    | some d => exact pointCloud (phase v.1.2 hr) h (s.2.2 d z)
  · apply append
    · exact append (pointCloud (phase s.2.1 hr) h (Int.mul_nonneg (Int.natCast_nonneg _) g))
        (rays (phase v.2 hr) h g _)
    · intro p hp
      rw [sparse_cells] at hp
      exact fits_ok (phase s.1 hr) p hp

theorem ahead (v : w.Valid) (x i : Nat) : 0 ≤ w.distance x i := by
  have speed := Int.le_of_lt v.law.slow
  have vel : 0 < w.a.velocity := Int.sub_pos.mpr v.law.faster
  exact Int.add_nonneg
    (Int.mul_nonneg (Int.natCast_nonneg _) (Int.le_of_lt vel))
    (Int.mul_nonneg (Int.natCast_nonneg _) speed)

theorem at_loop (v : w.Valid) (x j i : Nat) (hj : j < w.rounds x) :
    w.a.outside (some (w.relative j)) (w.left x (j+1)) i =
      some (w.atTurn x j+i*w.a.speed) := by
  have h := Route.where_at v x j hj
  simp only [Engine.outside,carry,Option.map_some,Option.some.injEq,Int.natCast_zero,
    Int.zero_mul,Int.add_zero] at h ⊢
  rw [← Int.add_assoc,h]

theorem at_tick (v : w.Valid) (ok : f.templates w = true)
    (x i : Nat) (hi : i < w.span x) : f.secure w.a (w.film x i) := by
  simp only [templates,Bool.and_eq_true,List.all_eq_true,List.mem_range] at ok
  obtain ⟨⟨⟨⟨_,base⟩,op⟩,loop⟩,ending⟩ := ok
  have coreOk (j : Nat) : f.throughout (core w.cs j) w.a.tick = true :=
    base _ (Nat.mod_lt j v.rotor.nonempty)
  have speed := Int.le_of_lt v.law.slow
  unfold Route.span at hi
  simp only [Route.film,splice]
  split
  · next before =>
    split
    · split
      · refine ⟨coreOk i,clear ..,?_⟩
        intro d hd
        simp only [Route.rising,Engine.riseFilm,Engine.origin,Option.some.injEq] at hd
        rw [← hd]
        exact ahead v x i
      · refine ⟨coreOk _,op _ (by omega),?_⟩
        simp [Route.opening,Engine.stripFilm,Engine.outside,carry]
    · let t := i-(w.chase x+w.lead.size)
      have bound : t/w.loop.size < w.rounds x := by
        rw [Nat.div_lt_iff_lt_mul v.loop]
        unfold Route.closing Route.time at before
        unfold t
        omega
      refine ⟨coreOk _,loop _ (Nat.mod_lt _ v.loop),?_⟩
      intro d hd
      simp only [repeatFilm,Route.turning,Engine.stripFilm] at hd
      rw [at_loop v _ _ _ bound,Option.some.injEq] at hd
      rw [← hd]
      exact Int.add_nonneg (ahead v _ _) (Int.mul_nonneg (Int.natCast_nonneg _) speed)
  · refine ⟨ending _ (by omega),clear ..,?_⟩
    intro d hd
    simp only [Route.ending,Engine.tailFilm,Option.some.injEq] at hd
    rw [← hd]
    exact Int.add_nonneg (ahead v _ _) (Int.mul_nonneg (Int.natCast_nonneg _) speed)

def clock (f : Fence) (xs : Pic) (m : Geometric.Model) :=
  f.throughout xs m.start && f.templates m.route

theorem clock_ok {xs : Pic} {m : Geometric.Model} (v : m.Valid xs)
    (ok : f.clock xs m = true) (t : Nat) : f.holds (run (live xs) t) := by
  rw [clock,Bool.and_eq_true] at ok
  by_cases early : t < m.start
  · exact past ok.1 early
  apply emitted (emit_ok v t)
  rw [Geometric.emit,ite_eq_right early]
  have loc := v.located (t := t) (by omega)
  have checked : f.vehicle m.route.a = true := by
    have e := ok.2
    simp only [templates,Bool.and_eq_true] at e
    exact e.1.1.1.1
  exact layout v.route.law checked
    (at_tick v.route ok.2 _ _ (v.inside loc)) (Nat.mod_lt _ v.route.law.pos)

#print axioms SuperCA.Mix.Fence.at_tick
#print axioms SuperCA.Mix.Fence.clock_ok
end SuperCA.Mix.Fence
