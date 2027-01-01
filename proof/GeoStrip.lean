-- Each proposed edge describes the few cells at the front of a finite
-- packet stack. Checking the smallest allowed stack suffices. A common
-- prefix of any length lifts the entire trajectory, including in-flight
-- collisions. The external ship can also be placed farther away.
import GeoRise
set_option autoImplicit false
set_option maxHeartbeats 2800000
namespace SuperCA.Geometric
open Space Region Region.Layer

structure Edge where
  outside : Nat
  tip : Pic
  deriving Inhabited

abbrev Strip := Array Edge

def equals (xs ys : Pic) := sameLive (distinct xs) ys

theorem equals_ok {xs ys : Pic} (ok : equals xs ys = true) : live xs = live ys := by
  rw [← live_distinct xs]
  exact sameLive_sound (distinctND _) ok

namespace Engine

def expand (a : Engine) : Nat → Pic → Pic
  | 0,tip => tip
  | k+1,tip => ((a.expand k tip).map fun q => add q (scale a.gap a.axis)) ++ a.word

theorem expand_ok (a : Engine) (k : Nat) (tip : Pic) :
    live (a.expand k tip) = a.train k (live tip) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [expand,Meeting.joined,live_map,ih,train,train,stack]; rfl

def before (a : Engine) (es : Strip) (last : Pic) (i : Nat) :=
  if i < es.size then
    let e := Index.get es i
    a.expand e.outside e.tip
  else last

def after (a : Engine) (e : Edge) :=
  a.expand e.outside (Blocks.simulate e.tip a.tick ++ a.word)

theorem after_ok (a : Engine) (e : Edge) :
    live (a.after e) = a.emerged e.tip e.outside := by
  rw [after,expand_ok,Meeting.joined,Blocks.simCorrect]
  rfl

def outside (a : Engine) (d : Option Int) (x i : Nat) :=
  carry d (x*a.gap+i*a.speed)

def checkStrip (a : Engine) (es : Strip) (d : Option Int) (first last : Pic) :=
  equals (a.before es last 0) first &&
  (List.range es.size).all fun i =>
    let e := Index.get es i
    0 < e.outside &&
    a.bufferCheck e.tip (a.relative (a.outside d 0 i) e.outside) &&
    equals (a.after e) (a.before es last (i+1))

theorem relative_le (a : Engine) {d e : Option Int} (le : Farther d e)
    (x k i : Nat) :
    Farther (a.relative (a.outside d 0 i) k)
      (a.relative (a.outside e x i) (x+k)) := by
  cases d <;> cases e <;>
    simp only [Farther,relative,outside,carry,Option.map_some,Int.natCast_add] at * <;> grind

def stripFilm (a : Engine) (cs : Rotor) (es : Strip) (j x : Nat) (d : Option Int) : Film :=
  fun i =>
    let e := Index.get es i
    ⟨core cs (j+i),e.tip,x+e.outside,a.outside d x i⟩

def stripState (a : Engine) (cs : Rotor) (es : Strip) (last : Pic) (j x : Nat)
    (d : Option Int) (i : Nat) :=
  a.join (a.outside d x i) (core cs (j+i)) (a.train x (live (a.before es last i)))

theorem strip_tick {a : Engine} {cs : Rotor} {es : Strip} {d e : Option Int}
    {first last : Pic} (law : a.Law) (rot : Periodic a cs)
    (ok : a.checkStrip es d first last = true) (le : Farther d e) (j x i : Nat)
    (hi : i < es.size) :
    Tick a (a.stripFilm cs es j x e i) (a.stripState cs es last j x e i)
      (a.stripState cs es last j x e (i+1)) := by
  simp only [checkStrip,Bool.and_eq_true,List.all_eq_true,List.mem_range,decide_eq_true_eq] at ok
  obtain ⟨⟨pos,guard⟩,matched⟩ := ok.2 i hi
  let z := Index.get es i
  have buf := (buffer_ok guard).later (a.relative_le le x z.outside i)
  have step := advance law (rot.source (j+i)) (rot.spawn (j+i)) buf
    (by unfold z; intro zero; omega)
  have eq : carry (a.outside e x i) a.speed = a.outside e x (i+1) := by
    rw [outside,outside,carry_add]
    congr 1 <;> grind
  have endEq := equals_ok matched
  rw [after_ok] at endEq
  have lift : a.emerged z.tip (x+z.outside) =
      a.train x (live (a.before es last (i+1))) := by
    rw [← endEq,emerged,emerged,train,train,train,stack_add]
  have startEq : a.train x (live (a.before es last i)) =
      a.train (x+z.outside) (live z.tip) := by
    rw [before,ite_eq_left hi,expand_ok,train,train,train,stack_add]
  rw [eq,lift,Nat.add_assoc] at step
  rw [stripState,startEq,stripState]
  exact step

theorem strip {a : Engine} {cs : Rotor} {es : Strip} {d e : Option Int}
    {first last : Pic} (law : a.Law) (rot : Periodic a cs)
    (ok : a.checkStrip es d first last = true) (le : Farther d e) (j x : Nat) :
    Clip a es.size (a.stripFilm cs es j x e)
      (a.join (a.outside e x 0) (core cs j) (a.train x (live first)))
      (a.join (a.outside e x es.size) (core cs (j+es.size)) (a.train x (live last))) := by
  have h := Clip.steps (a.stripState cs es last j x e) (strip_tick law rot ok le j x)
  have eq := equals_ok (Bool.and_eq_true _ _ |>.mp ok).1
  rw [stripState,eq,Nat.add_zero,stripState,show a.before es last es.size = last by
    simp [before]] at h
  exact h

#print axioms SuperCA.Geometric.Engine.strip
end Engine
end SuperCA.Geometric
