import HalfTurn
set_option autoImplicit false
set_option maxHeartbeats 2100000
namespace Region.Corridor
open Band Road

def Path (r : Road) (x v : Int) := ∀ n : Nat, x+n*v ∈ r.inv n x

theorem endpoints (v w c e x : Int) (n : Nat) :
    x+n*v ∈ repeats v w c e x n ∧ x+n*w ∈ repeats v w c e x n := by
  unfold repeats
  constructor
  · exact List.mem_map.mpr ⟨0,List.mem_range.mpr (by omega),by simp⟩
  · exact List.mem_map.mpr ⟨n,List.mem_range.mpr (by omega),by grind⟩

theorem velocities {r : Road} {skew : Int} (hr : ok skew r = true)
    {x : Int} (h : 0 < (Band.linear x r).2) :
    ∃ v w : Int, v < w ∧ Path r x v ∧ Path r x w := by
  induction r with
  | last v => simp [Band.linear] at h
  | gap v c e tail ih =>
    simp only [ok,Bool.and_eq_true,decide_eq_true_eq] at hr
    rw [Band.linear] at h
    split at h
    · contradiction
    next ge =>
      split at h
      · next small =>
        refine ⟨v,tail.speed,hr.1.1.1,?_,?_⟩
        · intro n
          rw [inv,ite_eq_right ge,ite_eq_left small]
          exact (endpoints _ _ _ _ _ _).1
        · intro n
          rw [inv,ite_eq_right ge,ite_eq_left small]
          exact (endpoints _ _ _ _ _ _).2
      next large =>
        split at h
        · contradiction
        next big =>
          obtain ⟨a,b,le,u,w⟩ := ih hr.2 h
          refine ⟨a,b,le,?_,?_⟩
          · intro n
            rw [inv,ite_eq_right ge,ite_eq_right large,ite_eq_right big]
            exact u n
          · intro n
            rw [inv,ite_eq_right ge,ite_eq_right large,ite_eq_right big]
            exact w n

theorem leftPaths {r : Road} {cut : Int} (hr : leftOK cut r = true)
    {x : Int} (h : 0 < (Band.linear x r).2) :
    Path r x 0 ∧ ∃ v : Int, v < 0 ∧ Path r x v := by
  cases r with
  | last => simp [Band.linear] at h
  | gap v c e tail =>
    cases tail with
    | gap => contradiction
    | last w =>
      simp only [leftOK,decide_eq_true_eq] at hr
      obtain ⟨hv,rfl,rfl,_⟩ := hr
      simp only [Band.linear,speed] at h
      by_cases lt : x < c
      · simp [lt] at h
      by_cases hit : x < c+(0-v)
      · refine ⟨?_,v,hv,?_⟩
        · intro n
          simpa only [inv,speed,lt,hit,↓reduceIte] using (endpoints v 0 c 2 x n).2
        · intro n
          simpa only [inv,speed,lt,hit,↓reduceIte] using (endpoints v 0 c 2 x n).1
      · simp only [lt,hit,↓reduceIte] at h
        by_cases w : x < c+(0-v)+2 <;> simp only [w,↓reduceIte] at h <;> contradiction

def Outer (m : Model) (p : P) : Prop :=
  let (x,y) := m.grid.tile p
  x < m.plan.cut-2 ∧ 0 < (Band.linear x m.plan.left).2 ∧ 0 < (Band.linear y m.plan.vert).2

def Slab (m : Model) (p : P) : Prop :=
  let (x,y) := m.grid.tile p
  m.plan.cut ≤ x ∧ x < m.plan.cut+m.plan.a ∧ 0 < (Band.linear y m.plan.vert).2

theorem growing {m : Model} {xs : List P} (h : 0 < (Band.total m xs).second) :
    ∃ p ∈ xs, Outer m p ∨ Slab m p := by
  have aux (ys : List P) (a : Poly)
      (more : a.second < (ys.foldl (fun s q => s.plus (Band.weight m q)) a).second) :
      ∃ p ∈ ys, 0 < (Band.weight m p).second := by
    induction ys generalizing a with
    | nil => simp at more
    | cons p ps ih =>
      by_cases h : 0 < (Band.weight m p).second
      · exact ⟨p,by simp,h⟩
      rw [List.foldl_cons] at more
      obtain ⟨q,hq,e⟩ := ih (a.plus (Band.weight m p)) (by
        change a.second + (Band.weight m p).second < _
        omega)
      exact ⟨q,List.mem_cons_of_mem _ hq,e⟩
  obtain ⟨p,hp,g⟩ := aux xs ⟨0,0,0⟩ h
  refine ⟨p,hp,?_⟩
  simp only [Band.weight,tilePoly,outerPoly,slabPoly] at g
  simp only [Outer,Slab]
  split at g
  · left
    exact ⟨by assumption,Nat.pos_of_mul_pos_left (Nat.pos_of_mul_pos_right g),Nat.pos_of_mul_pos_left g⟩
  split at g
  · contradiction
  split at g
  · right
    exact ⟨by omega,by assumption,g⟩
  · contradiction

theorem outerPoints {m : Model} {xs : List P} {p : P}
    (hp : p ∈ xs) (g : Outer m p) {v w : Int}
    (x : Path m.plan.left (m.grid.tile p).1 v)
    (y : Path m.plan.vert (m.grid.tile p).2 w) (n : Nat) :
    m.grid.slide p (n*v) (n*w) ∈ Band.expand m xs n := by
  have u : (m.grid.tile p).1 < m.plan.cut-2 := g.1
  refine List.mem_flatMap.mpr ⟨p,hp,?_⟩
  simp only [points,tiles,ite_eq_left u,List.mem_map]
  refine ⟨(_, _),(mem_product _ _ _ _).mpr ⟨x n,y n⟩,?_⟩
  unfold fromTile
  dsimp only
  congr 1 <;> omega

theorem slabPoints {m : Model} {xs : List P} {p : P} (hp : p ∈ xs)
    (lo : m.plan.cut ≤ (m.grid.tile p).1) (hi : (m.grid.tile p).1 < m.plan.cut+m.plan.a)
    (n j : Nat) (hj : j ≤ n) {z : Int} (hz : z ∈ m.plan.vert.inv j (m.grid.tile p).2) :
    m.grid.slide p (((n:Int)-j)*m.plan.a) (z-(m.grid.tile p).2) ∈ Band.expand m xs n := by
  refine List.mem_flatMap.mpr ⟨p,hp,?_⟩
  have lo' : ¬ (m.grid.tile p).1 < m.plan.cut-2 := by omega
  simp only [points,tiles,ite_eq_right lo',ite_eq_right (Int.not_lt.mpr lo),
    ite_eq_left hi,List.mem_map]
  refine ⟨(column m.plan n (m.grid.tile p).1 j,z),?_,?_⟩
  · exact List.mem_flatMap.mpr ⟨j,List.mem_range.mpr (by omega),List.mem_map.mpr ⟨_,hz,rfl⟩⟩
  · simp only [fromTile,column]
    congr 1 <;> omega

#print axioms Region.Corridor.growing
end Region.Corridor
