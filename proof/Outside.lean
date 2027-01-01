import Extrema
import Escorts
set_option autoImplicit false
set_option maxHeartbeats 1800000
open Space Region Region.Layer

namespace FourMovers
def w := (Layer.program cert).body
def cs := (Layer.program cert).cuts
def xs := simulate seed 56
def b := live seed
def time (n : Nat) := 56 + 4*n
def early (n : Nat) := run b (time n)
def ru : P × P := (⟨74,-11⟩,⟨1,-1⟩)
def rd : P × P := (⟨74,74⟩,⟨1,1⟩)
def lu : P × P := (⟨-11,-11⟩,⟨-1,-1⟩)
def ld : P × P := (⟨-11,74⟩,⟨-1,1⟩)
def east : P × P := (⟨72,30⟩,⟨2,0⟩)
def west : P × P := (⟨-8,30⟩,⟨-2,0⟩)
def corners := [ru,rd,lu,ld]
theorem checked : test w xs cs = true := by native_decide
theorem hp : w.period = 4 := by native_decide

theorem shape (n : Nat) : early n = atPhase w 0 n xs cs := by
  have u := solution (w := w) rfl checked
  have e := u.board 0 u.hp n
  rw [Nat.zero_add,hp,Nat.mul_comm] at e
  unfold early time b
  rw [run_add,← simCorrect]
  exact e

-- All four oblique support lines have a unique maximizer that moves
-- diagonally, one tile every four generations.
theorem cornersCheck : (corners.all fun z =>
    upper w.c xs cs 4 z.2 2 z true && decide (z ∈ fleet xs cs)) = true := by native_decide

theorem spike (z : P × P) (hz : z ∈ corners) (n : Nat) (hn : 4 ≤ n) :
    onCell (early n) (tip z n) ∧ ∀ q : P, onCell (early n) q →
    proj z.2 q ≤ proj z.2 (tip z n) ∧
    (proj z.2 q = proj z.2 (tip z n) → q = tip z n) := by
  have m := List.all_eq_true.mp cornersCheck z hz
  simp only [Bool.and_eq_true,decide_eq_true_eq] at m
  rw [shape]
  refine ⟨(splitCycle checked _ _).mpr (.inr ⟨z,m.2,rfl⟩),?_⟩
  intro q hq
  have hi := upper_sound rfl checked m.1 hn q hq
  exact ⟨hi.1,hi.2 rfl⟩

def axisChart : Chart := ⟨⟨32,32⟩,⟨2,0⟩,⟨0,2⟩,⟨0,0⟩,5,3⟩
deriving instance DecidableEq for Chart
theorem grid : w.c = axisChart := by native_decide

private theorem sameKey (z : P × P) (hz : z = east ∨ z = west) (n : Nat) :
    key w.c n (sub (tip z n) (scale n w.c.drift)) = key w.c 0 z.1 := by
  rw [grid]
  rcases hz with rfl|rfl <;>
    simp [east,west,axisChart,key,ix,iy,Chart.pad,Chart.d,sub,tip,add,
      scale,det,idx,cap,move,Key.ext_iff,P.ext_iff] <;>
    repeat' first | omega | constructor | split at *

theorem sidesCheck :
    upper w.c xs cs 4 ⟨1,0⟩ 2 east false = true ∧
    upper w.c xs cs 4 ⟨-1,0⟩ 2 west false = true ∧
    east.1 ∈ core xs cs ∧ west.1 ∈ core xs cs := by native_decide

theorem sideCell (z : P × P) (hz : z = east ∨ z = west) (n : Nat) :
    onCell (early n) (tip z n) := by
  rw [shape,splitCycle checked]
  left
  have h : z.1 ∈ core xs cs := by
    rcases hz with rfl|rfl
    · exact sidesCheck.2.2.1
    · exact sidesCheck.2.2.2
  have start : w.start = 0 := rfl
  have ok := core_ok checked
  have body := bodyForm ok start (Region.verified ok).positive
  unfold onCell
  rw [← Nat.zero_add (n*w.period),body n (tip z n),sameKey z hz n]
  have e := body 0 z.1
  rw [Nat.zero_mul,Nat.zero_add,run,Int.natCast_zero,
    show sub z.1 (scale 0 w.c.drift) = z.1 by ext <;> simp [sub,scale]] at e
  rw [← e]
  exact (live_spec _ _).mpr h

theorem sides (n : Nat) (hn : 4 ≤ n) (q : P) (liveQ : onCell (early n) q) :
    -8-2*(n:Int) ≤ q.x ∧ q.x ≤ 72+2*(n:Int) := by
  rw [shape] at liveQ
  have hi := (upper_sound rfl checked sidesCheck.1 hn q liveQ).1
  have lo := (upper_sound rfl checked sidesCheck.2.1 hn q liveQ).1
  simp only [proj,tip,scale,add,east,west] at hi lo
  omega

#print axioms FourMovers.spike
#print axioms FourMovers.sides
#print axioms FourMovers.sideCell
end FourMovers
