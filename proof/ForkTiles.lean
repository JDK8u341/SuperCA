import WarpTiles
set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace Region.Output
open Space Band Band.Road

-- At the young end the transverse index is fixed, so the lift is affine
-- over the whole segment. Older sources remain behind the moving hinge.
theorem head_points {s : Fork.Scheme} (q : P) (n : Nat)
    (hx : s.cut+s.a ≤ (s.grid.tile q).1) (h : Fork.Good s) :
    points s.flat q n = (s.plan.right.inv n (s.grid.tile q).1).map
      (fun i => s.grid.slide q (i-(s.grid.tile q).1) 0) := by
  have := h.slow
  have lo : ¬(s.grid.tile q).1 < s.cut-2 := by omega
  have cut : ¬(s.grid.tile q).1 < s.cut := by omega
  simp only [points,Fork.Scheme.flat,Fork.Scheme.plan,tiles,lo,cut,Int.not_lt.mpr hx,
    ↓reduceIte,product,List.map_cons,List.map_nil]
  generalize inv n _ _ = is
  induction is with
  | nil => rfl
  | cons i is ih =>
    rw [List.flatMap_cons,List.map_append,ih]
    simp [fromTile]

theorem noLift {s : Fork.Scheme} (h : Fork.Good s) {q p : P} {n : Nat}
    (plain : ¬(s.hinge ≤ (s.grid.tile q).1 ∧ s.split ≤ (s.grid.tile q).2))
    (hp : p ∈ points s.flat q n) : Fork.embed s n p = p := by
  by_cases young : s.cut+s.a ≤ (s.grid.tile q).1
  · rw [head_points _ _ young h] at hp
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hp
    by_cases low : (s.grid.tile q).2 < s.split
    · simp only [Fork.embed,slide_tile h.grid,Int.add_zero,Fork.up,ite_eq_left low,
        Int.sub_self,slide_zero]
    have lt : (s.grid.tile q).1 < s.hinge := by omega
    have before : (s.grid.tile q).1 < s.gap := by have := h.right; omega
    simp only [Fork.Scheme.plan,inv,ite_eq_left before,List.mem_singleton] at hi
    have width : Fork.width s n ((s.grid.tile q).1+(i-(s.grid.tile q).1)) = 0 := by
      rw [Fork.width,show max 0 ((s.grid.tile q).1+(i-(s.grid.tile q).1)-s.hinge-n*s.a) = 0
        by omega,Int.mul_zero]
    simp only [Fork.embed,slide_tile h.grid,Fork.up,width,Int.add_zero,ite_self,Int.sub_self,slide_zero]
  · have e := (points_spec h.model _ _ _).mp hp
    have pos := folded h.model n p
    rw [e] at pos
    have f := (Bool.and_eq_true_iff.mp h.model).2
    have bound := right_bound f n (s.grid.tile p).1
    have small : (s.grid.tile p).1 < s.cut+s.a*((n:Int)+1) := by
      by_cases ge : s.cut+s.a*((n:Int)+1) ≤ (s.grid.tile p).1
      · have low := bound.mpr ge
        have ha := h.slow
        have posA := Int.mul_nonneg (show 0 ≤ s.a by omega) (show 0 ≤ (n:Int)+1 by omega)
        have step : ¬(s.grid.tile p).1 < s.cut-2 := by omega
        simp only [Fork.Scheme.flat,fold2,Fork.Scheme.plan,step,Int.not_lt.mpr ge,
          ↓reduceIte] at pos
        exact False.elim (young (by rw [pos]; exact low))
      · omega
    rw [Int.mul_add,Int.mul_one,Int.mul_comm s.a] at small
    have width : Fork.width s n (s.grid.tile p).1 = 0 := by
      have := h.left
      rw [Fork.width,show max 0 ((s.grid.tile p).1-s.hinge-n*s.a) = 0 by omega,Int.mul_zero]
    simp only [Fork.embed,width,Fork.up,Int.add_zero,ite_self,Int.sub_self,slide_zero]

theorem source_bounds {s : Fork.Scheme} (h : Fork.Good s) {x : Int} {a : Strand}
    (e : source x s.plan.right = some a) : s.a ≤ a.speed ∧ 0 ≤ a.step := by
  simp only [Fork.Scheme.plan,source] at e
  have hf := h.fast
  split at e
  · cases e; simp [Strand.speed,Strand.step]
  split at e
  · cases e; simp only [Strand.speed,Strand.step,speed] <;> omega
  split at e
  · contradiction
  · cases e; simp only [Strand.speed,Strand.step]; omega

def push (s : Fork.Scheme) (dx dy : Int) :=
  add (scale dx s.grid.u) (scale (s.slope*dy) s.grid.v)

def lifted (s : Fork.Scheme) (q : P) (n : Nat) (x : Strand) :=
  [segment (add (Fork.embed s 0 q) (scale n (push s x.speed (x.speed-s.a))))
    (push s x.step x.step) (x.last n)]

theorem lift_formula {s : Fork.Scheme} (h : Fork.Good s) {q : P}
    (front : s.hinge ≤ (s.grid.tile q).1 ∧ s.split ≤ (s.grid.tile q).2)
    (n i : Nat) {x : Strand} (v : s.a ≤ x.speed) (d : 0 ≤ x.step) :
    Fork.embed s n (s.grid.slide q (n*x.speed+i*x.step) 0) =
      add (add (Fork.embed s 0 q) (scale n (push s x.speed (x.speed-s.a))))
        (scale i (push s x.step x.step)) := by
  have a := Int.mul_le_mul_of_nonneg_left v (Int.natCast_nonneg n)
  have b := Int.mul_nonneg (Int.natCast_nonneg i) d
  have lo : ¬ (s.grid.tile q).2 < s.split := by omega
  simp only [Fork.embed,slide_tile h.grid,Int.add_zero,Fork.up,ite_eq_right lo,Fork.width,
    Int.zero_mul,Int.sub_zero,Int.max_eq_right (by omega : 0 ≤ (s.grid.tile q).1-s.hinge),
    Int.max_eq_right (by omega :
      0 ≤ (s.grid.tile q).1+(n*x.speed+i*x.step)-s.hinge-n*s.a)]
  ext <;> simp only [slide_xy,push,add,scale] <;> grind

def forkTerm (s : Fork.Scheme) (q : P) (n : Nat) :=
  let z := s.grid.tile q
  if s.hinge ≤ z.1 ∧ s.split ≤ z.2 then
    match source z.1 s.plan.right with
    | none => []
    | some x => lifted s q n x
  else terms s.flat q n

theorem forkTerm_ok {s : Fork.Scheme} (h : Fork.Good s) (q : P) (n : Nat) :
    Encodes (forkTerm s q n) ((points s.flat q n).map (Fork.embed s n)) := by
  simp only [forkTerm]
  split
  next front =>
    have young : s.cut+s.a ≤ (s.grid.tile q).1 := by have := h.left; omega
    rw [head_points q n young h,pos_eq]
    cases e : source (s.grid.tile q).1 s.plan.right with
    | none => simp [Encodes,size]
    | some x =>
      obtain ⟨v,d⟩ := source_bounds h e
      constructor
      · simp only [lifted,segment_size,List.length_map,Option.map_some,Option.getD_some,ps_len]
      · intro p hp
        obtain ⟨q',hq',rfl⟩ := List.mem_map.mp hp
        obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hq'
        simp only [Option.map_some,Option.getD_some] at hi
        obtain ⟨j,hj,rfl⟩ := ps_mem hi
        rw [show (s.grid.tile q).1 + n*x.speed+j*x.step-(s.grid.tile q).1 =
            n*x.speed+j*x.step by omega,lift_formula h front _ _ v d]
        exact segment_hit _ _ _ _ hj
  next plain =>
    have e : (points s.flat q n).map (Fork.embed s n) = points s.flat q n := by
      rw [← List.map_id (points s.flat q n)] -- normalize both sides before comparing
      simp only [List.map_map,Function.comp_id]
      exact List.map_congr_left (fun _ hp => noLift h plain hp)
    rw [e]
    exact terms_ok _ _ _

def fork (s : Fork.Scheme) (xs : List P) (n : Nat) :=
  (Fork.straight s xs).flatMap fun q => forkTerm s q n

theorem fork_ok {s : Fork.Scheme} (ok : s.ok = true) {xs : List P} (nd : xs.Nodup) (n : Nat) :
    Covers (fork s xs n) (Fork.draw s (live xs) n) := by
  have h := Fork.good ok
  have enc : Encodes (fork s xs n) (Fork.expand s xs n) := by
    rw [Fork.expand,Band.expand,List.map_flatMap]
    exact concat (fun q => forkTerm_ok h q n) _
  apply covers _ (Fork.counts ok nd n)
  refine ⟨by rw [enc.1,Fork.expandLen],?_⟩
  intro p hp
  exact enc.2 ((Fork.draw_spec h _ _ _).mp hp)

#print axioms Region.Output.fork_ok
#print axioms Region.Output.noLift
#print axioms Region.Output.lift_formula
end Region.Output
