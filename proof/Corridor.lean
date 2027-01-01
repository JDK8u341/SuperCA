-- A geometric obstruction to a single chart even with an arbitrary
-- finite number of translating layers. It concerns the entire infinite
-- future, with no restriction on the period or starting time.
import Extrema
set_option autoImplicit false
set_option maxHeartbeats 1800000
namespace Region.Corridor
open Space Layer

def opposite (p : P) : P := ⟨-p.x,-p.y⟩
theorem flip (h p : P) : proj (opposite h) p = -proj h p := by
  simp only [opposite,proj,Int.neg_mul]
  omega

-- Every fixed-width strip about the origin eventually stays empty.
def Opens (b : Board) (h : P) :=
  ∀ width : Int, ∃ T : Nat, ∀ t : Nat, T ≤ t → ∀ p : P, onCell (run b t) p →
    proj h p < -width ∨ width < proj h p

def Rich (b : Board) (h : P) :=
  ∀ A D : Nat, ∃ T : Nat, ∀ t : Nat, T ≤ t →
    ∃ xs : List P, xs.Nodup ∧ A+D*t < xs.length ∧
      ∀ q ∈ xs, onCell (run b t) q ∧ proj h q ≤ 0

theorem flipped {b : Board} {h : P} (g : Opens b h) : Opens b (opposite h) := by
  intro w
  obtain ⟨t,u⟩ := g w
  refine ⟨t,?_⟩
  intro s hs q hq
  rw [flip]
  have := u s hs q hq
  omega

-- A ray going towards the positive side cannot start on the negative
-- side once the empty strip is wider than its single-step displacement.
theorem ray {b : Board} {h : P} (g : Opens b h) {p : Nat} (hp : 0 < p) {v : P}
    (pos : 0 ≤ proj h v) :
    ∃ T : Nat, ∀ t : Nat, T ≤ t → ∀ q : P,
      (∀ j : Nat, onCell (run b (t+j*p)) (tip (q,v) j)) → 0 < proj h q := by
  obtain ⟨T,width⟩ := g (proj h v)
  refine ⟨T,?_⟩
  intro t ht q path
  by_cases side : 0 < proj h q
  · exact side
  have neg (j : Nat) : proj h (tip (q,v) j) ≤ 0 := by
    induction j with
    | zero => simpa [proj_tip] using (Int.le_of_not_gt side)
    | succ j ih =>
      have e := width _ (by exact Nat.le_trans ht (Nat.le_add_right _ _)) _ (path (j+1))
      simp only [proj_tip,Int.natCast_add,Int.natCast_one,Int.add_mul,Int.one_mul] at e ih ⊢
      omega
  obtain ⟨S,strong⟩ := g (-proj h q)
  have lo : S ≤ t+S*p := by have := Nat.le_mul_of_pos_right S hp; omega
  have e := strong _ lo _ (path S)
  have a := neg S
  have := Int.mul_nonneg (Int.natCast_nonneg S) pos
  simp only [proj_tip] at a e
  omega

-- One chosen phase, sampled for every cycle, suffices. Outside the edge
-- bands every point persists along a ray with the same common drift.
structure Representation (b : Board) where
  c : Chart
  s : Nat
  p : Nat
  ks : List Key
  movers : List (P × P)
  valid : Region.valid c = true
  pos : 0 < p
  keys : Correct c ks
  atTime : ∀ n : Nat, ∀ q : P, onCell (run b (s+n*p)) q ↔
    key c n (sub q (scale n c.drift)) ∈ ks ∨ ∃ a ∈ movers, q = tip a n

theorem bulk {b : Board} (a : Representation b) {q : P} {n : Nat}
    (mem : key a.c n (sub q (scale n a.c.drift)) ∈ a.ks)
    (z : (key a.c n (sub q (scale n a.c.drift))).band = 0) (j : Nat) :
    onCell (run b (a.s+n*a.p+j*a.p)) (tip (q,a.c.drift) j) := by
  rw [Nat.add_assoc,← Nat.add_mul]
  apply (a.atTime _ _).mpr
  left
  have pos : sub (tip (q,a.c.drift) j) (scale (n+j) a.c.drift) =
      sub q (scale n a.c.drift) := by
    ext <;> simp only [sub,tip,add,scale,Int.add_mul] <;> omega
  rw [Int.natCast_add,pos]
  have eq : key a.c ((n:Int)+j) (sub q (scale n a.c.drift)) =
            key a.c n (sub q (scale n a.c.drift)) := by
    simp only [key] at z ⊢
    congr 1
    omega
  rwa [eq]

def rim {b : Board} (a : Representation b) := a.ks.filter edge
def spine {b : Board} (a : Representation b) (n : Nat) :=
  located a.c n (rim a) ++ a.movers.map (fun p => tip p n)

theorem rim_correct {b : Board} (a : Representation b) : Correct a.c (rim a) :=
  ⟨a.keys.1.filter _,fun k hk => a.keys.2 k (List.mem_filter.mp hk).1⟩

theorem linear {b : Board} (a : Representation b) :
    (total a.c (rim a)).second = 0 := by
  suffices ∀ xs : List Key, (total a.c (xs.filter edge)).second = 0 from this _
  intro xs
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.filter_cons]
    split
    · next e =>
      change (weight a.c x).second + (total a.c (xs.filter edge)).second = 0
      rw [ih,weight,e]
      cases fx a.c x <;> cases fy a.c x <;> rfl
    · exact ih

theorem size {b : Board} (a : Representation b) (n : Nat) :
    (spine a n).length =
      (total a.c (rim a)).base + a.movers.length + (total a.c (rim a)).first*n := by
  rw [spine,List.length_append,List.length_map,locatedLen,Poly.eval,linear,Nat.zero_mul]
  omega

theorem obstruction {b : Board} {h : P} (g : Opens b h) (rich : Rich b h)
    (a : Representation b) (pos : 0 ≤ proj h a.c.drift) : False := by
  obtain ⟨T,ray'⟩ := ray g a.pos pos
  obtain ⟨S,heavy⟩ := rich ((total a.c (rim a)).base+a.movers.length) (total a.c (rim a)).first
  let n := T+S
  have ge := Nat.le_mul_of_pos_right n a.pos
  obtain ⟨xs,nd,len,live⟩ := heavy (a.s+n*a.p) (by unfold n at *; omega)
  have sub : xs ⊆ spine a n := by
    intro q hq
    obtain ⟨hit,side⟩ := live q hq
    rcases (a.atTime _ _).mp hit with mem|⟨z,hz,rfl⟩
    · apply List.mem_append.mpr
      left
      rw [located_spec a.valid (rim_correct a),rim,List.mem_filter,edge,decide_eq_true_eq]
      refine ⟨mem,?_⟩
      intro z
      exact (Int.not_lt.mpr side) (ray' _ (by unfold n at *; omega) q (bulk a mem z))
    · exact List.mem_append.mpr (.inr (List.mem_map.mpr ⟨_,hz,rfl⟩))
  have le := nd.length_le_of_subset sub
  rw [size] at le
  have := Nat.mul_le_mul_left (total a.c (rim a)).first (show n ≤ a.s+n*a.p by omega)
  omega

theorem impossible {b : Board} {h : P} (g : Opens b h) (l : Rich b h)
    (r : Rich b (opposite h)) (a : Representation b) : False := by
  by_cases pos : 0 ≤ proj h a.c.drift
  · exact obstruction g l a pos
  · exact obstruction (flipped g) r a (by rw [flip]; omega)

#print axioms Region.Corridor.impossible
end Region.Corridor
