-- A moving source emits a fixed batch on every return. Other travellers
-- can have arbitrary velocities in this coordinate system. Both a gun
-- and a moving source leaving stationary debris are covered.
import LinearOrbit
import MeetingBounds
import BlockCells
set_option autoImplicit false
set_option maxHeartbeats 2200000
namespace SuperCA.Linear
open Space Region Region.Layer Fleet

structure Model where
  start : Nat
  period : Nat
  drift : P
  core : List P
  others : List Part
  emissions : List Part
  deriving Inhabited

def Model.heads (w : Model) : List Part := ⟨⟨0,0⟩,w.core⟩ :: w.others

def coords (gs : List Part) := gs.flatMap Part.cells

theorem coords_spec (gs : List Part) : live (coords gs) = picture 0 gs := by
  induction gs with
  | nil => rfl
  | cons a as ih =>
    change live (a.cells ++ coords as) = _
    rw [Meeting.joined,ih,picture,Fleet.zero]

def wraps (p : Nat) (v : P) (gs : List Part) :=
  gs.all fun a => Blocks.connects a.cells (a.cells.map (fun q => add q (add a.delta v))) p

def spawn (w : Model) :=
  Blocks.connects w.core ((w.core ++ coords w.emissions).map (fun q => add q w.drift)) w.period

def check (xs : List P) (w : Model) :=
  0 < w.period && Blocks.connects xs (coords w.heads) w.start && spawn w &&
  wraps w.period w.drift w.others && wraps w.period w.drift w.emissions &&
  scan (phase 0 w.heads) (phase 0 w.emissions) w.period

theorem wrapped {p : Nat} {v : P} {gs : List Part} (ok : wraps p v gs = true)
    (n : Nat) : picture n (phase p gs) = shift v (picture (n+1) gs) := by
  induction gs with
  | nil => rfl
  | cons a as ih =>
    rw [wraps,List.all_cons,Bool.and_eq_true] at ok
    change union (part ⟨a.delta,simulate a.cells p⟩ n) (picture n (phase p as)) = _
    have h := Blocks.connected ok.1
    rw [live_map] at h
    rw [ih ok.2,part,simCorrect,h,picture,part]
    funext x y
    simp only [union,shift,scale,add,Int.natCast_succ]
    congr 2 <;> grind

theorem stationary (xs : List P) (n : Nat) :
    part ⟨⟨0,0⟩,xs⟩ n = live xs := by
  funext x y
  simp [part,shift,scale]

theorem head_cycle {w : Model} (ok : spawn w = true)
    (cl : wraps w.period w.drift w.others = true) (n : Nat) :
    picture n (phase w.period w.heads) =
    shift w.drift (union (picture (n+1) w.heads) (picture 0 w.emissions)) := by
  have h := Blocks.connected (show Blocks.connects _ _ _ = true from ok)
  rw [live_map,Meeting.joined,coords_spec] at h
  change union (part ⟨⟨0,0⟩,simulate w.core w.period⟩ n)
    (picture n (phase w.period w.others)) = _
  rw [stationary,simCorrect,h,wrapped cl,Model.heads,picture,stationary]
  funext x y
  simp only [union,shift,Bool.or_assoc,Bool.or_left_comm,Bool.or_comm]

theorem batch_cycle {p : Nat} {v : P} {es : List Part}
    (ok : wraps p v es = true) (n : Nat) :
    union (shift v (picture 0 es)) (copies (phase p es) n) = shift v (copies es (n+1)) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [copies,wrapped ok]
    conv => rhs; rw [copies]
    rw [show union (shift v (picture 0 es))
        (union (shift v (picture (n+1) es)) (copies (phase p es) n)) =
        union (shift v (picture (n+1) es))
          (union (shift v (picture 0 es)) (copies (phase p es) n)) by
            funext x y; simp only [union,Bool.or_left_comm],ih]
    rfl

theorem scene_cycle {w : Model} (ok : spawn w = true)
    (a : wraps w.period w.drift w.others = true)
    (b : wraps w.period w.drift w.emissions = true) (n : Nat) :
    scene (phase w.period w.heads) (phase w.period w.emissions) n =
      shift w.drift (scene w.heads w.emissions (n+1)) := by
  rw [scene,head_cycle ok a,scene]
  change union (union (shift w.drift (picture (n+1) w.heads))
    (shift w.drift (picture 0 w.emissions))) _ = _
  have e (x y z : Board) : union (union x y) z = union x (union y z) := by
    funext i j; simp only [union,Bool.or_assoc]
  rw [e,batch_cycle b]
  rfl

theorem scene_zero (gs es : List Part) (n : Nat) :
    scene (phase 0 gs) (phase 0 es) n = scene gs es n := by
  have eq : copies (phase 0 es) n = copies es n := by
    induction n with
    | zero => rfl
    | succ n ih => rw [copies,phase_zero,ih,copies]
  rw [scene,phase_zero,eq,scene]

theorem pieces {gs es : List Part} {p : Nat}
    (ok : scan (phase 0 gs) (phase 0 es) p = true) (r : Nat) (hr : r < p) :
    compatible (phase r gs) (phase r es) = true ∧ 0 < mass (phase r es) := by
  simpa only [Nat.zero_add] using scan_ok 0 ok r hr

theorem inside {gs es : List Part} {p : Nat}
    (ok : scan (phase 0 gs) (phase 0 es) p = true) (n r : Nat) (hr : r ≤ p) :
    run (scene gs es n) r = scene (phase r gs) (phase r es) n := by
  induction r with
  | zero => rw [scene_zero]; rfl
  | succ r ih =>
    rw [run,ih (by omega),step_scene (pieces ok r hr).1]

structure Valid (xs : List P) (w : Model) : Prop where
  pos : 0 < w.period
  nonempty : ∀ r : Nat, r < w.period → 0 < mass (phase r w.emissions)
  full : ∀ r : Nat, r < w.period → ∀ n : Nat,
    run (live xs) (w.start+r+n*w.period) =
      shift (scale n w.drift) (scene (phase r w.heads) (phase r w.emissions) n)
  size : ∀ r : Nat, r < w.period → ∀ n : Nat,
    Population (run (live xs) (w.start+r+n*w.period))
      (mass (phase r w.heads) + n*mass (phase r w.emissions))

theorem solution {xs : List P} {w : Model} (ok : check xs w = true) : Valid xs w := by
  simp only [check,Bool.and_eq_true,decide_eq_true_eq] at ok
  have base := Blocks.connected ok.1.1.1.1.2
  rw [coords_spec] at base
  have orbit (n : Nat) : run (live xs) (w.start+n*w.period) =
      shift (scale n w.drift) (scene w.heads w.emissions n) := by
    induction n with
    | zero =>
      rw [Nat.zero_mul,Nat.add_zero,base]
      funext x y
      simp [shift,scale,scene,union,copies]
    | succ n ih =>
      rw [Nat.succ_mul,← Nat.add_assoc,run_add,ih,move_run,inside ok.2 n _ (Nat.le_refl _),
          scene_cycle ok.1.1.1.2 ok.1.1.2 ok.1.2]
      funext x y
      simp only [shift,scale,Int.natCast_succ]
      congr 1 <;> grind
  have result (r : Nat) (hr : r < w.period) (n : Nat) :
      run (live xs) (w.start+r+n*w.period) =
      shift (scale n w.drift) (scene (phase r w.heads) (phase r w.emissions) n) := by
    rw [Nat.add_right_comm,run_add _ (w.start+n*w.period),orbit,move_run,inside ok.2 n r (by omega)]
  refine ⟨ok.1.1.1.1.1,fun r hr => (pieces ok.2 r hr).2,result,?_⟩
  intro r hr n
  rw [result r hr n]
  exact shift_count (count_scene (pieces ok.2 r hr).1 n) _

#print axioms SuperCA.Linear.solution
end SuperCA.Linear
