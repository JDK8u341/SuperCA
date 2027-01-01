-- Classify *every* translation of a fixed moving component in an
-- unbounded quadrant. The constants in this file describe a test family.
-- No coordinates or output values are supplied to the search algorithm.
import ContactCases
import PathDecision
set_option autoImplicit false
set_option maxHeartbeats 1800000
namespace ContactCases.Placement
open Space Region Region.Layer SuperCA

def offsets (n : Nat) : List P :=
  (List.range n).flatMap fun (i : Nat) =>
    (List.range n).map fun (j : Nat) => ⟨(i:Int)-4,(j:Int)-4⟩

def moved (d : P) := a.map (fun p => add p d)
def closeOffsets := (offsets 25).filter (fun d => decide (0 ≤ d.x+d.y ∧ d.x+d.y < 17))
def margin : Bool :=
  (List.range w.period).all fun r =>
    (simulate a r).all fun p => (simulate b r).all fun q =>
      decide (proj v q + 2*one v < proj v p + 17)
def touchOK (d : P) := contact path v w (moved d) b []
def agrees (d : P) (t : Nat) : Bool :=
  connects (moved d ++ b) (simulate (moved d) t ++ simulate b t) t
def wrongOffsets := (offsets 8).filter (fun d => decide (d.x+d.y < 0))

def firstError (d : P) : Nat :=
  if d.x+d.y ≤ -2 then 1 else if d.x%2 = 0 then 6 else 2

def observed (d : P) : Bool :=
  ((List.range (firstError d)).all fun t => agrees d t) && !agrees d (firstError d)

def origin (d : P) := union (live (moved d)) (live b)
def prediction (d : P) (t : Nat) := union (run (live (moved d)) t) (run (live b) t)
def Exact (d : P) : Prop := ∀ t : Nat, run (origin d) t = prediction d t
def Domain (d : P) : Prop := -4 ≤ d.x ∧ -4 ≤ d.y

theorem finite :
    closeOffsets.all touchOK = true ∧ wrongOffsets.all observed = true ∧
    margin = true ∧ bounded w [] v (proj v v) = true := by native_decide

theorem offsets_mem (n : Nat) (d : P) (hd : Domain d)
    (hx : d.x+4 < n) (hy : d.y+4 < n) : d ∈ offsets n := by
  unfold Domain at hd
  exact List.mem_flatMap.mpr ⟨(d.x+4).toNat,List.mem_range.mpr (by omega),
    List.mem_map.mpr ⟨(d.y+4).toNat,List.mem_range.mpr (by omega),
      by ext <;> dsimp <;> omega⟩⟩

theorem bodyOK : Layer.test w b [] = true := by
  have ok := checked.1
  rw [Layer.test,Bool.and_eq_true] at ok
  exact ok.2

theorem body : Layer.Result w b [] := solution rfl bodyOK

-- The diagonal support of the body advances by at most two per period.
-- Once the whole glider is beyond that support, no contact is possible.
theorem far (d : P) (large : 17 ≤ d.x+d.y) (t : Nat) :
    Works (run (live (moved d)) t) (run (live b) t) := by
  rw [moved,live_map,move_run]
  have wrap : run (shift d (live a)) w.period = shift v (shift d (live a)) := by
    rw [move_run,wrapAndWorks.1]
    funext i j
    unfold shift
    congr 1 <;> omega
  have early : ∀ r : Nat, r < w.period →
      Separated v (run (shift d (live a)) r) (run (live b) r) := by
    intro r hr p q hp hq
    have ok := finite.2.2.1
    simp only [margin,List.all_eq_true,List.mem_range,decide_eq_true_eq] at ok
    rw [move_run,← simCorrect] at hp
    rw [← simCorrect] at hq
    have h := ok r hr (sub p d) ((live_spec _ (sub p d)).mp hp) q ((live_spec _ q).mp hq)
    simp only [proj,sub,v,Int.one_mul] at h ⊢
    omega
  rw [← move_run]
  exact Apart.works (patch_side
    (forever body.hp wrap (body.bound v (proj v v) finite.2.2.2) early t))

theorem compatible (d : P) (hd : Domain d) (good : 0 ≤ d.x+d.y) (t : Nat) :
    Works (run (live (moved d)) t) (run (live b) t) := by
  by_cases large : 17 ≤ d.x+d.y
  · exact far d large t
  have mem : d ∈ closeOffsets := by
    apply List.mem_filter.mpr
    have hx := hd.1
    have hy := hd.2
    exact ⟨offsets_mem _ d hd (by omega) (by omega),decide_eq_true ⟨good,by omega⟩⟩
  have h := List.all_eq_true.mp finite.1 d mem
  exact (contact_sound (test_valid bodyOK) rfl body.hp body.board h).2 t

theorem live_join (xs ys : List P) : live (xs++ys) = union (live xs) (live ys) := by
  funext x y
  rw [Bool.eq_iff_iff,union,Bool.or_eq_true,live_spec _ ⟨x,y⟩,live_spec _ ⟨x,y⟩,
    live_spec _ ⟨x,y⟩,List.mem_append]

theorem agrees_iff (d : P) (t : Nat) :
    agrees d t = true ↔ run (origin d) t = prediction d t := by
  rw [agrees,connects_iff,live_join,live_join,simCorrect,simCorrect]
  rfl

theorem earliest (d : P) (hd : Domain d) (bad : d.x+d.y < 0) :
    (∀ t : Nat, t < firstError d → run (origin d) t = prediction d t) ∧
    run (origin d) (firstError d) ≠ prediction d (firstError d) := by
  have mem : d ∈ wrongOffsets := by
    have hx := hd.1
    have hy := hd.2
    exact List.mem_filter.mpr ⟨offsets_mem _ d hd (by omega) (by omega),decide_eq_true bad⟩
  have h := List.all_eq_true.mp finite.2.1 d mem
  simp only [observed,Bool.and_eq_true,List.all_eq_true,List.mem_range,
    Bool.not_eq_true',Bool.eq_false_iff,agrees_iff] at h
  exact ⟨h.1,fun eq => h.2 ((agrees_iff d _).mpr eq)⟩

theorem classification (d : P) (hd : Domain d) : Exact d ↔ 0 ≤ d.x+d.y := by
  constructor
  · intro ok
    by_cases bad : d.x+d.y < 0
    · exact False.elim ((earliest d hd bad).2 (ok _))
    · omega
  · intro good
    exact Works.runEq (compatible d hd good)

-- Disjointness is part of Works, so the same phase polynomial certifies
-- the exact census of each successful placement, not just the rate.
theorem samePopulation (d : P) (hd : Domain d) (good : 0 ≤ d.x+d.y)
    (t m : Nat) (h : Population (run (live (cells aligned)) t) m) :
    Population (run (origin d) t) m := by
  have ca : Population (run (live a) t) (simulate a t).length := by
    rw [← simCorrect]
    exact ⟨_,simND _ _,rfl,live_spec _⟩
  have cb : Population (run (live b) t) (simulate b t).length := by
    rw [← simCorrect]
    exact ⟨_,simND _ _,rfl,live_spec _⟩
  rw [independent] at h
  rw [population_unique h ((wrapAndWorks.2 t).count ca cb),(classification d hd).mpr good t]
  apply (compatible d hd good t).count _ cb
  rw [moved,live_map,move_run]
  exact shift_count ca d

theorem quadratic (d : P) (hd : Domain d) (good : 0 ≤ d.x+d.y) :
    Growth.Quadratic (origin d) := by
  obtain ⟨T,L,U,hl,hu,cert⟩ := positive
  refine ⟨T,L,U,hl,hu,fun t ht => ?_⟩
  obtain ⟨m,count,lo,hi⟩ := cert t ht
  exact ⟨m,samePopulation d hd good t m count,lo,hi⟩

#print axioms quadratic
#print axioms classification
#print axioms earliest
end ContactCases.Placement
