import Induction
import Lines
set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace Space

-- The representation below even permits extra cells and arbitrary integer
-- coordinates, directions and copy counts. Exact frames are a special case.
structure Point where
  x : Int
  y : Int

structure Progression where
  p : Point
  dx : Int
  dy : Int
  copies : Nat

def Progression.has (q : Progression) (x y : Int) : Prop :=
  ∃ j : Nat, j < q.copies ∧ x = q.p.x+j*q.dx ∧ y = q.p.y+j*q.dy

def Point.line (p : Point) : Line := ⟨1,0,p.x,by omega⟩

def Progression.line (q : Progression) : Line :=
  if h : q.dx=0 ∧ q.dy=0 then q.p.line
  else ⟨q.dy,-q.dx,q.dy*q.p.x + (-q.dx)*q.p.y,by omega⟩

theorem containsProgression (q : Progression) (x y : Int) (h : q.has x y) :
    q.line.on x y := by
  obtain ⟨j,_,rfl,rfl⟩ := h
  unfold Progression.line
  split
  · rename_i he
    simp [Point.line,Line.on,he.1]
  · simp only [Line.on]
    grind

-- One stored 64-bit mask per Word, one Pt per repeat seed.
-- The C++ bridge (Word >= 16 bytes and Pt >= 8 bytes) is documented separately.
structure Frame where
  words : Nat
  singles : List Point
  runs : List Progression
  packed : singles.length ≤ 64*words

def Frame.cost (f : Frame) := 16*f.words + 8*f.runs.length
def Frame.covers (f : Frame) (b : Board) : Prop :=
  ∀ x y, b x y = true →
    (∃ p ∈ f.singles, x=p.x ∧ y=p.y) ∨ (∃ q ∈ f.runs, q.has x y)
def Frame.lines (f : Frame) :=
  f.singles.map Point.line ++ f.runs.map Progression.line

theorem Frame.count (f : Frame) : f.lines.length ≤ 4*f.cost := by
  simp only [Frame.lines,List.length_append,List.length_map,Frame.cost]
  have h := f.packed
  omega

def covered (b : Board) (ls : List Line) :=
  ∀ x y, b x y = true → ∃ l ∈ ls, l.on x y

theorem Frame.asLines (f : Frame) (b : Board) (h : f.covers b) :
    covered b f.lines := by
  intro x y live
  rcases h x y live with ⟨p,hp,rfl,rfl⟩ | ⟨q,hq,hxy⟩
  · exact ⟨p.line,List.mem_append.mpr (.inl (List.mem_map.mpr ⟨p,hp,rfl⟩)),
           by simp [Line.on,Point.line]⟩
  · exact ⟨q.line,List.mem_append.mpr (.inr (List.mem_map.mpr ⟨q,hq,rfl⟩)),
           containsProgression q x y hxy⟩

theorem manyLive (ok : finiteCheck = true) (m t : Nat) (ht : 64 ≤ t) (room : m*m+2*m ≤ 2*(t/4))
    (i : Nat) (hi : i ≤ 2*m) :
    run seed t (2*((i:Int)-m)) (((i:Int)-m)*((i:Int)-m)) = true := by
  let z : Int := (i:Int)-m
  have range : z.natAbs ≤ m := by omega
  have sq : (z*z).natAbs ≤ m*m := by
    rw [Int.natAbs_mul]
    exact Nat.mul_le_mul range range
  have twice : (2*z).natAbs ≤ 2*m := by omega
  have hdist : dist (2*z) (z*z) ≤ 2*((t/4:Nat):Int) := by unfold dist; omega
  rw [allTimesGiven ok,stripe _ _ _ ht hdist]
  exact beq_iff_eq.mpr (by omega)

theorem noLines (ok : finiteCheck = true) (m t : Nat) (ht : 64 ≤ t) (room : m*m+2*m ≤ 2*(t/4))
    (ls : List Line) (few : ls.length ≤ m) : ¬ covered (run seed t) ls := by
  intro cover
  have bound := lineBound (m:Int) ls (List.range (2*m+1)) List.nodup_range (by
    intro i hi
    have hm := List.mem_range.mp hi
    obtain ⟨l,hl,eq⟩ := cover _ _ (manyLive ok m t ht room i (by omega))
    exact ⟨l,hl,decide_eq_true eq⟩)
  rw [List.length_range] at bound
  omega

-- No size bound, no matter how large, suffices for all natural times.
theorem noFixedLineBound (m : Nat) :
    ∃ t : Nat, ∀ ls : List Line, ls.length ≤ m → ¬ covered (run seed t) ls := by
  exact ⟨4*(m*m+2*m+16),noLines checked m _ (by omega) (by omega)⟩

def budget : Nat := 512*1024*1024
def target : Nat := 18446744073709551615

theorem noFrameGiven (ok : finiteCheck = true) (f : Frame) (hf : f.cost ≤ budget) :
    ¬ f.covers (run seed target) := by
  intro h
  have few : f.lines.length ≤ 2147483648 := by
    have := f.count
    unfold budget at hf
    omega
  exact noLines ok 2147483648 target (by decide) (by decide) f.lines few (f.asLines _ h)

theorem noFrameAtMax (f : Frame) (hf : f.cost ≤ budget) :
    ¬ f.covers (run seed target) := noFrameGiven checked f hf

-- The universal goal is refuted by a single concrete 64 x 64 input.
def universal : Prop :=
  ∀ b : Board, fits64 b → ∀ t : Nat, t < 2^64 →
    ∃ f : Frame, f.cost ≤ budget ∧ f.covers (run b t)

theorem fromFiniteCheck (ok : finiteCheck = true) : ¬ universal := by
  intro all
  obtain ⟨f,hf,cov⟩ := all seed seedFits target (by decide)
  exact noFrameGiven ok f hf cov

theorem notUniversal : ¬ universal := fromFiniteCheck checked

#print axioms fromFiniteCheck
#print axioms allTimes
#print axioms noFixedLineBound
#print axioms notUniversal
end Space
