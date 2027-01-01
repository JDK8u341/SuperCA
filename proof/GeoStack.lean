-- A periodic source emits one word per tick. The other end of the
-- word stack is an arbitrary finite board, including any interaction.
import MeetingBounds
set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace SuperCA.Geometric
open Region Space Region.Layer

def move (h : P) (d : Int) := shift (scale d h)
def empty : Board := fun _ _ => false

theorem move_zero (h : P) (b : Board) : move h 0 b = b := by
  funext x y; simp [move,shift,scale]

theorem move_add (h : P) (d e : Int) (b : Board) :
    move h d (move h e b) = move h (d+e) b := by
  funext x y
  simp only [move,shift,scale]
  congr 1 <;> grind

theorem move_union (h : P) (d : Int) (a b : Board) :
    move h d (union a b) = union (move h d a) (move h d b) := rfl

theorem uassoc (a b c : Board) : union (union a b) c = union a (union b c) := by
  funext x y; simp only [union,Bool.or_assoc]

theorem unitLeft (a : Board) : union empty a = a := by
  funext x y; simp [union,empty]

theorem unitRight (a : Board) : union a empty = a := by
  funext x y; simp [union,empty]

theorem joint {a b c : Board} {h : P} (ha : Separated h a c) (hb : Separated h b c) :
    Separated h (union a b) c := by
  intro p q hp hq
  exact (Bool.or_eq_true _ _ |>.mp hp).elim (fun u => ha p q u hq) (fun u => hb p q u hq)

theorem through {a b c : Board} {h : P} (ha : Separated h a b) (hb : Separated h b c)
    (present : ∃ p : P, b p.x p.y = true) : Separated h a c := by
  obtain ⟨r,hr⟩ := present
  intro p q hp hq
  have f := ha p r hp hr
  have g := hb r q hr hq
  simp only [one] at *
  omega

theorem project (h p : P) (d : Int) :
    proj h (sub p (scale d h)) + d * proj h h = proj h p := by
  simp only [proj,sub,scale]; grind

theorem together {a b : Board} {h : P} (ok : Separated h a b) (d : Int) :
    Separated h (move h d a) (move h d b) := by
  intro p q hp hq
  have := ok (sub p (scale d h)) (sub q (scale d h)) hp hq
  have := project h p d
  have := project h q d
  omega

theorem farther {a b : Board} {h : P} {d e : Int}
    (ok : Separated h (move h d a) b) (le : d ≤ e) :
    Separated h (move h e a) b := by
  intro p q hp hq
  let v := sub p (scale (e-d) h)
  have eq : sub v (scale d h) = sub p (scale e h) := by
    ext <;> simp only [v,sub,scale] <;> grind
  have atV : move h d a v.x v.y = true := by
    change a (sub v (scale d h)).x (sub v (scale d h)).y = true
    rw [eq]
    exact hp
  have sq (x : Int) : 0 ≤ x*x := by
    by_cases u : 0 ≤ x
    · exact Int.mul_nonneg u u
    · have ne : 0 ≤ -x := by omega
      rw [show x*x = (-x)*(-x) by grind]
      exact Int.mul_nonneg ne ne
  have norm : 0 ≤ proj h h := Int.add_nonneg (sq _) (sq _)
  have grow := Int.mul_nonneg (show 0 ≤ e-d by omega) norm
  have front := ok v q atV hq
  have e1 : proj h v + (e-d)*proj h h = proj h p := project _ _ _
  omega

def stack (h : P) (g : Int) (w : Board) : Nat → Board → Board
  | 0,b => b
  | n+1,b => union (move h g (stack h g w n b)) w

theorem stack_add (h : P) (g : Int) (w : Board) (a b : Nat) (s : Board) :
    stack h g w (a+b) s = stack h g w a (stack h g w b s) := by
  induction a with
  | zero => simp [stack]
  | succ a ih => rw [Nat.succ_add,stack,ih,stack]

theorem stack_extra (h : P) (g : Int) (w : Board) (n : Nat) (a b : Board) :
    stack h g w n (union a b) = union (move h (n*g) a) (stack h g w n b) := by
  induction n with
  | zero => simp [stack,move_zero]
  | succ n ih =>
    rw [stack,ih,move_union,move_add,uassoc,stack]
    rw [show ((n+1:Nat):Int)*g = g+n*g by grind]

-- After a tick the core has emitted a fresh word at position zero.
-- All old words have advanced one slot. The far end is still at n*g.
theorem roll (h : P) (g : Int) (w : Board) (n : Nat) (b : Board) :
    union (stack h g (move h g w) n b) w = stack h g w n (union b w) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    conv => rhs; rw [stack]
    rw [← ih,move_union,stack]

structure Clear (h : P) (g : Int) (w z : Board) : Prop where
  present : ∃ p : P, w p.x p.y = true
  spaced : Separated h (move h g w) w
  last : Separated h (move h g z) w

theorem Clear.boundary {h : P} {g : Int} {w z : Board} (s : Clear h g w z) (n : Nat) :
    Separated h (move h g (stack h g w n z)) w := by
  induction n with
  | zero => exact s.last
  | succ n ih =>
    rw [stack,move_union]
    obtain ⟨p,hp⟩ := s.present
    have mid : ∃ q : P, move h g w q.x q.y = true := by
      refine ⟨add p (scale g h),?_⟩
      simpa [move,shift,add] using hp
    exact joint (through (together ih g) s.spaced mid) s.spaced

theorem Clear.base {h : P} {g : Int} {w z c : Board} (s : Clear h g w z)
    (front : Separated h w c) (n : Nat) (zero : n = 0 → Separated h z c) :
    Separated h (stack h g w n z) c := by
  cases n with
  | zero => exact zero rfl
  | succ n => exact joint (through (s.boundary n) front s.present) front

theorem Clear.stepStack {h : P} {g : Int} {w z : Board} (s : Clear h g w z)
    (n : Nat) : step (stack h g w n z) = stack h g (step w) n (step z) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [stack,step_union (s.boundary n),move,move_step,ih,stack]
    rfl

theorem Clear.countStack {h : P} {g : Int} {w z : Board} (s : Clear h g w z)
    {a b : Nat} (pa : Population w a) (pb : Population z b) (n : Nat) :
    Population (stack h g w n z) (b+n*a) := by
  induction n with
  | zero => simpa [stack] using pb
  | succ n ih =>
    rw [stack,Nat.succ_mul,← Nat.add_assoc]
    exact union_count (s.boundary n) (shift_count ih _) pa

#print axioms SuperCA.Geometric.Clear.stepStack
#print axioms SuperCA.Geometric.Clear.countStack
end SuperCA.Geometric
