-- One tile per cell in a moving group or in an emission phase. A line
-- stores its endpoint index, so querying a huge time never walks its ages.
import LinearModel
import FleetDump
set_option autoImplicit false
set_option maxHeartbeats 2400000
namespace SuperCA.Linear
open Space Region Region.Layer Region.Output Fleet

-- Stationary debris is exported in order of creation, moving streams
-- in order of increasing age. Either convention covers the same board.
def ray (v d q : P) (last : Nat) : Tile :=
  if add d v == ⟨0,0⟩ then .line (add q v) v last
  else .line (add q (scale (last+1:Nat) v)) d last

theorem ray_card (v d q : P) (h : Nat) : (ray v d q h).card = h+1 := by
  unfold ray; split <;> rfl

theorem ray_hit (v d q : P) (h j : Nat) (hj : j ≤ h) :
    add (add q (scale j d)) (scale (h+1:Nat) v) ∈ (ray v d q h).points := by
  unfold ray
  split
  · next a =>
    rw [line_mem]
    refine ⟨h-j,by omega,?_⟩
    simp only [beq_iff_eq,P.ext_iff,add] at a
    ext <;> simp only [add,scale,Int.natCast_succ,Int.natCast_sub hj] <;> grind
  · rw [line_mem]
    exact ⟨j,hj,by ext <;> simp only [add] <;> omega⟩

def trains (v : P) (es : List Part) : Nat → List Tile
  | 0 => []
  | h+1 => es.flatMap fun a => a.cells.map fun q => ray v a.delta q h

theorem trains_size (v : P) (es : List Part) (n : Nat) :
    size (trains v es n) = n*mass es := by
  cases n with
  | zero => simp [trains,size]
  | succ h =>
    induction es with
    | nil => simp [trains,size,mass]
    | cons a as ih =>
      rw [trains,List.flatMap_cons,size_append,mass,Nat.mul_add,← ih,trains]
      congr 1
      simp only [size,List.map_map,Function.comp_def,ray_card]
      generalize a.cells = xs
      induction xs with
      | nil => simp
      | cons q qs tail =>
        rw [List.map_cons,List.sum_cons,tail,List.length_cons,Nat.mul_succ,Nat.add_comm]

theorem in_batch {es : List Part} {n : Nat} {q : P} (ok : copies es n q.x q.y = true) :
    ∃ j : Nat, j < n ∧ picture j es q.x q.y = true := by
  induction n with
  | zero => contradiction
  | succ n ih =>
    rw [copies,union,Bool.or_eq_true] at ok
    rcases ok with a|a
    · exact ⟨n,Nat.lt_succ_self _,a⟩
    · obtain ⟨j,hj,h⟩ := ih a
      exact ⟨j,by omega,h⟩

theorem in_picture {as : List Part} {n : Nat} {q : P} (ok : picture n as q.x q.y = true) :
    ∃ a ∈ as, ∃ p ∈ a.cells, add p (scale n a.delta) = q := by
  induction as with
  | nil => contradiction
  | cons a as ih =>
    rw [picture,union,Bool.or_eq_true] at ok
    rcases ok with a1|a1
    · rw [part,← live_map,live_spec] at a1
      exact ⟨a,List.mem_cons_self ..,List.mem_map.mp a1⟩
    · obtain ⟨b,hb,h⟩ := ih a1
      exact ⟨b,List.mem_cons_of_mem _ hb,h⟩

theorem trains_tally (v : P) (es : List Part) (n : Nat) :
    Tally (trains v es n) (shift (scale n v) (copies es n)) (n*mass es) := by
  refine ⟨trains_size _ _ _,?_⟩
  intro q ok
  obtain ⟨j,hj,h⟩ := in_batch (q := sub q (scale n v)) (es := es) (n := n) ok
  obtain ⟨a,ha,p,hp,eq⟩ := in_picture h
  cases n with
  | zero => omega
  | succ n =>
    apply List.mem_flatMap.mpr
    refine ⟨ray v a.delta p n, List.mem_flatMap.mpr ⟨a,ha,List.mem_map.mpr ⟨p,hp,rfl⟩⟩,?_⟩
    have hit := ray_hit v a.delta p n j (by omega)
    rw [eq,show add (sub q (scale (n+1:Nat) v)) (scale (n+1:Nat) v) = q by
      ext <;> simp [add,sub]] at hit
    exact hit

def points (v : P) (gs : List Part) (n : Nat) :=
  sparse ((Fleet.listed n gs).map fun q => add q (scale n v))

theorem points_tally (v : P) (gs : List Part) (n : Nat) :
    Tally (points v gs n) (shift (scale n v) (picture n gs)) (mass gs) := by
  constructor
  · rw [points,← Output.length,sparse_cells,List.length_map]
    induction gs with
    | nil => rfl
    | cons a as ih => rw [Fleet.listed,List.length_append,List.length_map,ih,mass]
  · intro q h
    rw [points,sparse_cells,← live_spec,live_map,Fleet.listed_eq]
    exact h

def render (v : P) (gs es : List Part) (n : Nat) := points v gs n ++ trains v es n

theorem rendering (v : P) (gs es : List Part) (n : Nat) :
    Tally (render v gs es n) (shift (scale n v) (scene gs es n)) (mass gs + n*mass es) :=
  combine (points_tally v gs n) (trains_tally v es n)

theorem term_bound (v : P) (gs es : List Part) (n : Nat) :
    (render v gs es n).length ≤ mass gs + mass es := by
  have a : (points v gs n).length = mass gs := by
    rw [← (points_tally v gs n).len,points,← Output.length,sparse_cells]
    simp [sparse]
  rw [render,List.length_append,a]
  apply Nat.add_le_add_left
  cases n with
  | zero => simp [trains]
  | succ h =>
    induction es with
    | nil => simp [trains,mass]
    | cons b bs ih =>
      rw [trains,List.flatMap_cons,List.length_append,List.length_map,mass]
      exact Nat.add_le_add_left ih _

#print axioms SuperCA.Linear.rendering
#print axioms SuperCA.Linear.term_bound
end SuperCA.Linear
