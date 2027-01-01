-- A phase is a finite collection of moving groups and one new batch
-- per stream. Its geometric meaning is defined for every cycle index.
import LinearSeparation
set_option autoImplicit false
set_option maxHeartbeats 1800000
namespace SuperCA.Linear
open Space Region Region.Layer Fleet

def scene (gs es : List Part) (n : Nat) := union (picture n gs) (copies es n)

def compatible (gs es : List Part) :=
  Fleet.disjoint gs && Fleet.disjoint es && separated gs es && separated es es

def advance (gs : List Part) : List Part :=
  gs.map fun a => { a with cells := sparseStep a.cells }

def scan (gs es : List Part) : Nat → Bool
  | 0 => true
  | k+1 => (compatible gs es && 0 < mass es) && scan (advance gs) (advance es) k

theorem advance_phase (gs : List Part) (r : Nat) :
    advance (phase r gs) = phase (r+1) gs := by
  simp [advance,phase,List.map_map,Function.comp_def,simulate]

theorem scan_ok {gs es : List Part} (s : Nat) {p : Nat}
    (ok : scan (phase s gs) (phase s es) p = true) (r : Nat) (hr : r < p) :
    compatible (phase (s+r) gs) (phase (s+r) es) = true ∧
    0 < mass (phase (s+r) es) := by
  induction p generalizing s r with
  | zero => omega
  | succ p ih =>
    rw [scan,Bool.and_eq_true,advance_phase,advance_phase] at ok
    cases r with
    | zero => simpa only [Nat.add_zero,Bool.and_eq_true,decide_eq_true_eq] using ok.1
    | succ r => rw [← Nat.add_assoc,Nat.add_right_comm]; exact ih _ ok.2 r (by omega)

theorem phase_zero (gs : List Part) (n : Nat) : picture n (phase 0 gs) = picture n gs := by
  induction gs with
  | nil => rfl
  | cons a as ih =>
    change union (part ⟨a.delta,simulate a.cells 0⟩ n) (picture n (phase 0 as)) = _
    rw [ih,part,simCorrect,picture]
    rfl

theorem step_picture {gs : List Part} {r : Nat}
    (d : Fleet.disjoint (phase r gs) = true) (n : Nat) :
    step (picture n (phase r gs)) = picture n (phase (r+1) gs) := by
  induction gs with
  | nil => rfl
  | cons a as ih =>
    change Fleet.disjoint (⟨a.delta,simulate a.cells r⟩ :: phase r as) = true at d
    rw [Fleet.disjoint,Bool.and_eq_true] at d
    change step (union (part ⟨a.delta,simulate a.cells r⟩ n) (picture n (phase r as))) =
      union (part ⟨a.delta,simulate a.cells (r+1)⟩ n) (picture n (phase (r+1) as))
    rw [apart_step (apart_list d.1 n),ih d.2,part,part,move_step,simCorrect,simCorrect]
    rfl

theorem step_copies {es : List Part} {r : Nat}
    (d : Fleet.disjoint (phase r es) = true)
    (s : separated (phase r es) (phase r es) = true) (n : Nat) :
    step (copies (phase r es) n) = copies (phase (r+1) es) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [copies,copies,apart_step (older s n n (Nat.le_refl _)),step_picture d,ih]

theorem step_scene {gs es : List Part} {r : Nat}
    (ok : compatible (phase r gs) (phase r es) = true) (n : Nat) :
    step (scene (phase r gs) (phase r es) n) = scene (phase (r+1) gs) (phase (r+1) es) n := by
  simp only [compatible,Bool.and_eq_true] at ok
  rw [scene,scene,apart_step (older ok.1.2 n n (Nat.le_refl _)),step_picture ok.1.1.1,
    step_copies ok.1.1.2 ok.2]

theorem count_picture {gs : List Part} {r : Nat} (d : Fleet.disjoint (phase r gs) = true)
    (n : Nat) : Population (picture n (phase r gs)) (mass (phase r gs)) := by
  induction gs with
  | nil => exact ⟨[],by simp,rfl,by intro q; simp [phase,picture]⟩
  | cons a as ih =>
    change Fleet.disjoint (⟨a.delta,simulate a.cells r⟩ :: phase r as) = true at d
    rw [Fleet.disjoint,Bool.and_eq_true] at d
    exact apart_count (apart_list d.1 n) (shift_count ⟨_,simND _ _,rfl,live_spec _⟩ _) (ih d.2)

theorem count_copies {es : List Part} {r : Nat} (d : Fleet.disjoint (phase r es) = true)
    (s : separated (phase r es) (phase r es) = true) (n : Nat) :
    Population (copies (phase r es) n) (n*mass (phase r es)) := by
  induction n with
  | zero => exact ⟨[],by simp,by simp,by intro q; simp [copies]⟩
  | succ n ih =>
    rw [Nat.succ_mul,Nat.add_comm (n*mass (phase r es)),copies]
    exact apart_count (older s n n (Nat.le_refl _)) (count_picture d n) ih

theorem count_scene {gs es : List Part} {r : Nat}
    (ok : compatible (phase r gs) (phase r es) = true) (n : Nat) :
    Population (scene (phase r gs) (phase r es) n)
      (mass (phase r gs) + n*mass (phase r es)) := by
  simp only [compatible,Bool.and_eq_true] at ok
  exact apart_count (older ok.1.2 n n (Nat.le_refl _)) (count_picture ok.1.1.1 n)
    (count_copies ok.1.1.2 ok.2 n)

#print axioms SuperCA.Linear.step_scene
#print axioms SuperCA.Linear.count_scene
end SuperCA.Linear
