-- Periodic groups on the integer plane. The velocity proposals can be
-- arbitrary. Only translation closure and pairwise phase separation
-- are used to prove the result for all future generations.
import Superposition
set_option autoImplicit false
set_option maxHeartbeats 1900000
namespace SuperCA.Fleet
open Region Region.Layer Space

structure Part where
  delta : P
  cells : List P
  deriving Inhabited

def part (a : Part) (n : Nat) := shift (scale n a.delta) (live a.cells)

def picture (n : Nat) : List Part → Board
  | [] => fun _ _ => false
  | a::as => union (part a n) (picture n as)

def mass : List Part → Nat
  | [] => 0
  | a::as => a.cells.length + mass as

def phase (r : Nat) (as : List Part) : List Part :=
  as.map fun a => { a with cells := simulate a.cells r }

def outward (x u y v : Int) := decide (x+2 < y ∧ u ≤ v ∨ y+2 < x ∧ v ≤ u)

theorem outward_safe {x u y v : Int} (e : outward x u y v = true) (n : Nat) :
    x + n*u + 2 < y+n*v ∨ y+n*v+2 < x+n*u := by
  simp only [outward,decide_eq_true_eq] at e
  rcases e with h|h
  · have := Int.mul_le_mul_of_nonneg_left h.2 (Int.natCast_nonneg n)
    omega
  · have := Int.mul_le_mul_of_nonneg_left h.2 (Int.natCast_nonneg n)
    omega

-- If neither axis already separates the rays, test the 25 possible
-- offsets at exactly the common integer times at which they can occur.
def clear (p v q w : P) : Bool :=
  outward p.x v.x q.x w.x || outward p.y v.y q.y w.y ||
    (near p).all (fun s => !meet s v q w)

theorem clear_safe {p v q w : P} (ok : clear p v q w = true) (n : Nat) :
    ¬ ((add p (scale n v)).x-2 ≤ (add q (scale n w)).x ∧
       (add q (scale n w)).x ≤ (add p (scale n v)).x+2 ∧
       (add p (scale n v)).y-2 ≤ (add q (scale n w)).y ∧
       (add q (scale n w)).y ≤ (add p (scale n v)).y+2) := by
  intro h
  simp only [clear,Bool.or_eq_true] at ok
  simp only [add,scale] at h
  rcases ok with (u|u)|u
  · have := outward_safe u n; omega
  · have := outward_safe u n; omega
  · let s := sub (add q (scale n w)) (scale n v)
    have inRange : s ∈ near p := mem_near (by simp only [s,sub,add,scale]; omega)
      (by simp only [s,sub,add,scale]; omega)
    have yes := met (q := s) (v := v) (p := q) (d := w) (n := n)
      (by ext <;> simp [s,sub,add])
    have no := List.all_eq_true.mp u s inRange
    simp [yes] at no

def avoids (a b : Part) : Bool :=
  a.cells.all fun p => b.cells.all fun q => clear p a.delta q b.delta

theorem apart_pair {a b : Part} (ok : avoids a b = true) (n : Nat) :
    Apart (part a n) (part b n) := by
  intro z
  by_cases free : EmptyAt (part a n) z
  · exact .inl free
  right
  intro i j hi hj
  cases h : part b n (z.x+i) (z.y+j) with
  | false => rfl
  | true =>
    exfalso
    apply free
    intro u k hu hk
    cases g : part a n (z.x+u) (z.y+k) with
    | false => rfl
    | true =>
      let p := sub ⟨z.x+u,z.y+k⟩ (scale n a.delta)
      let q := sub ⟨z.x+i,z.y+j⟩ (scale n b.delta)
      simp only [avoids,List.all_eq_true] at ok
      have safe := clear_safe (ok p ((live_spec _ p).mp g) q ((live_spec _ q).mp h)) n
      exfalso
      apply safe
      simp only [p,q,sub,add]
      omega

theorem apart_list {a : Part} {as : List Part} (ok : as.all (avoids a) = true)
    (n : Nat) : Apart (part a n) (picture n as) := by
  induction as with
  | nil =>
    intro p
    exact .inr (by intro i j hi hj; rfl)
  | cons b bs ih =>
    rw [List.all_cons,Bool.and_eq_true] at ok
    intro p
    rcases apart_pair ok.1 n p with h|h
    · exact .inl h
    rcases ih ok.2 p with g|g
    · exact .inl g
    right
    intro i j hi hj
    rw [picture,union,h i j hi hj,g i j hi hj]
    rfl

def disjoint : List Part → Bool
  | [] => true
  | a::as => as.all (avoids a) && disjoint as

def closes (p : Nat) (a : Part) : Bool :=
  connects a.cells (a.cells.map (fun q => add q a.delta)) p

def test (p : Nat) (as : List Part) : Bool :=
  as.all (closes p) && (List.range p).all fun r => disjoint (phase r as)

structure Valid (p : Nat) (as : List Part) : Prop where
  frame : ∀ r : Nat, r < p → ∀ n : Nat,
    run (picture 0 as) (r+n*p) = picture n (phase r as)
  count : ∀ r : Nat, r < p → ∀ n : Nat,
    Population (run (picture 0 as) (r+n*p)) (mass (phase r as))

theorem zero (a : Part) : part a 0 = live a.cells := by
  funext x y
  simp [part,shift,scale]

theorem solution {p : Nat} (hp : 0 < p) {as : List Part} (ok : test p as = true) :
    Valid p as := by
  induction as with
  | nil =>
    have off (t : Nat) : run (picture 0 []) t = (fun _ _ => false) := by
      induction t with
      | zero => rfl
      | succ t ih => rw [run,ih]; rfl
    constructor
    · intro r hr n; exact off _
    · intro r hr n
      rw [off]
      exact ⟨[],by simp,rfl,by intro q; simp⟩
  | cons a as ih =>
    simp only [test,List.all_cons,Bool.and_eq_true,List.all_eq_true,List.mem_range,
      phase,List.map_cons,disjoint] at ok
    have tail : test p as = true := by
      simp only [test,Bool.and_eq_true,List.all_eq_true,List.mem_range]
      exact ⟨ok.1.2,fun r hr => (ok.2 r hr).2⟩
    have valid := ih tail
    have wrap : run (live a.cells) p = shift a.delta (live a.cells) := by
      rw [connected (show connects _ _ _ = true from ok.1.1),live_map]
    have move (r n : Nat) : run (live a.cells) (r+n*p) =
        part ⟨a.delta,simulate a.cells r⟩ n := by
      rw [period_run wrap,part,simCorrect]
    have sep (t : Nat) : Apart (run (live a.cells) t) (run (picture 0 as) t) := by
      let r := t%p
      have hr := Nat.mod_lt t hp
      have e : t = r+t/p*p := by unfold r; rw [Nat.mul_comm,Nat.add_comm,Nat.div_add_mod]
      rw [e,move,valid.frame r hr]
      apply apart_list
      exact List.all_eq_true.mpr (ok.2 r hr).1
    constructor
    · intro r hr n
      rw [picture,zero,apart_run sep,move,valid.frame r hr]
      rfl
    · intro r hr n
      rw [picture,zero,apart_run sep]
      have left : Population (run (live a.cells) (r+n*p)) (simulate a.cells r).length := by
        rw [move,part]
        exact shift_count ⟨_,simND _ _,rfl,live_spec _⟩ _
      exact apart_count (sep _) left (valid.count r hr n)

#print axioms SuperCA.Fleet.clear_safe
#print axioms SuperCA.Fleet.solution
end SuperCA.Fleet
