-- A collision with no surviving traveller. Moving the two starting
-- groups apart postpones both the first error and complete extinction
-- by an arbitrary number of periods, even on the infinite plane.
import Overtake
import MeetingGrowth
import MeetingSearch
set_option autoImplicit false
set_option maxHeartbeats 2200000
namespace Annihilation
open Region Space Region.Layer Overtake

def source := include_str "../examples/annihilation.txt"
def certificate := include_str "../certificates/annihilation.scx"
def ship := (cells source).filter fun p => decide (53 ≤ p.y)
def ships := gs ++ ship
def east (k t : Nat) := run (shift (offset k) (live ship)) t
def free (k t : Nat) := union (left k t) (east k t)
def packet (k t : Nat) := run (free k 0) t
def seed (k : Nat) :=
  ((gs.map (fun p => add p (ahead k))) ++ (ship.map (fun p => add p (offset k)))) ++ plain

theorem initial (k : Nat) : live (seed k) = union (free k 0) core := by
  rw [seed,joined,joined,live_map,live_map]
  rfl

theorem eastPeriod : run (live ship) 4 = shift d (live ship) := by
  have h : connects ship (ship.map (fun p => add p d)) 4 = true := by native_decide
  rw [connected h,live_map]

theorem localBounds : (List.range 4).all (fun r =>
    (simulate ship r).all fun p => decide (80 ≤ p.x+p.y ∧ 53 ≤ p.y)) = true := by
  native_decide

theorem eastBound (k t : Nat) (p : P) (hit : east k t p.x p.y = true) :
    80+2*((t/4:Nat):Int) ≤ p.x+p.y ∧ 53+k ≤ p.y := by
  have h := localBounds
  simp only [List.all_eq_true,List.mem_range,decide_eq_true_eq] at h
  let q := sub (sub p (offset k)) (scale (t/4:Nat) d)
  rw [east,move_run,show t=t%4+t/4*4 by omega,period_run eastPeriod,← simCorrect] at hit
  have e := h (t%4) (by omega) q ((live_spec _ q).mp hit)
  simp only [q,sub,Overtake.offset,scale,d,Int.mul_zero] at e
  omega

theorem travel (k t : Nat) (ht : t ≤ k*4) : packet k t = free k t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    have sep : Apart (left k t) (east k t) := by
      apply patch_side (h := ⟨0,-1⟩)
      intro p q hp hq
      have a := (leftBound k t p hp).2.1
      have b := (eastBound k t q hq).2
      simp only [proj,Int.neg_one_mul,Int.zero_mul,Int.zero_add,
        show one ⟨0,-1⟩ = 1 by decide]
      omega
    change step (packet k t) = _
    rw [ih (by omega),free,apart_step sep]
    rfl

theorem freeLater (k t : Nat) : free k (t+k*4) =
    shift (common k) (union (run g t) (run (live ship) t)) := by
  have e : east k (t+k*4) = shift (common k) (run (live ship) t) := by
    rw [east,move_run,period_run eastPeriod]
    funext x y
    simp only [shift,common,d,Overtake.offset,scale]
    congr 1 <;> omega
  rw [free,e,left_later,left,zeroAhead]
  rfl

theorem packetLater (k t : Nat) : packet k (k*4+t) =
    shift (common k) (run (live ships) t) := by
  have e := freeLater k 0
  rw [Nat.zero_add] at e
  rw [packet,run_add,show run (free k 0) (k*4) = free k (k*4) from travel k _ (by omega),
    e,move_run,ships,joined]
  rfl

theorem approach : (List.range 97).all (fun t =>
    sameLive (simulate ships t) (simulate gs t ++ simulate ship t)) = true := by native_decide

theorem before (k t : Nat) (ht : t < 97+k*4) : packet k t = free k t := by
  by_cases early : t ≤ k*4
  · exact travel _ _ early
  obtain ⟨j,rfl⟩ : ∃ j, t = k*4+j := ⟨t-k*4,by omega⟩
  have eq := sameLive_sound (simND _ _) (List.all_eq_true.mp approach j (List.mem_range.mpr (by omega)))
  rw [simCorrect,joined,simCorrect,simCorrect] at eq
  rw [packetLater,eq,Nat.add_comm,freeLater]
  rfl

theorem clear : (List.range 107).all (fun t =>
    (simulate ships t).all fun p => decide (77+2*((t/4:Nat):Int) ≤ p.x+p.y)) =
    true := by native_decide

theorem gone : run (live ships) 107 = (fun _ _ => false) := by
  have h : connects ships [] 107 = true := by native_decide
  rw [connected h]
  rfl

theorem vanished (k t : Nat) (ht : 107+k*4 ≤ t) : packet k t = (fun _ _ => false) := by
  obtain ⟨j,rfl⟩ : ∃ j, t = k*4+(107+j) := ⟨t-(107+k*4),by omega⟩
  clear ht
  rw [packetLater,run_add,gone]
  have e : run (fun _ _ => false) j = (fun _ _ => false) := by
    induction j with
    | zero => rfl
    | succ j ih => rw [run,ih]; rfl
  rw [e]
  rfl

theorem far (k t : Nat) (p : P) (hp : packet k t p.x p.y = true) :
    77+2*((t/4:Nat):Int) ≤ p.x+p.y := by
  by_cases early : t ≤ k*4
  · rw [travel k t early,free,union,Bool.or_eq_true] at hp
    rcases hp with a|b
    · have := (leftBound k t p a).1; omega
    · have := (eastBound k t p b).1; omega
  by_cases late : 107+k*4 ≤ t
  · rw [vanished k t late] at hp; contradiction
  obtain ⟨j,rfl⟩ : ∃ j, t = k*4+j := ⟨t-k*4,by omega⟩
  have h := clear
  simp only [List.all_eq_true,List.mem_range,decide_eq_true_eq] at h
  rw [packetLater,← simCorrect] at hp
  have a := h j (by omega) (sub p (common k)) ((live_spec _ _).mp hp)
  simp only [sub,common] at a
  omega

theorem flight (k t : Nat) :
    run (live (seed k)) t = union (packet k t) (run core t) := by
  rw [initial]
  apply apart_run
  intro j
  apply patch_side (h := v)
  intro p q hp hq
  have a := far k j p hp
  have b := coreBound j q hq
  simp only [proj,v,Int.one_mul,show one ⟨1,1⟩ = 2 by decide]
  omega

theorem restored (k t : Nat) (ht : 107+k*4 ≤ t) :
    run (live (seed k)) t = run core t := by
  rw [flight,vanished k t ht]
  funext x y
  exact Bool.false_or _

def forecast (k t : Nat) := union (free k t) (run core t)

theorem equalBefore (k t : Nat) (ht : t < 97+k*4) :
    run (live (seed k)) t = forecast k t := by rw [flight,before k t ht,forecast]

theorem miss :
    run (live ships) 97 79 52 = true ∧ union (run g 97) (run (live ship) 97) 79 52 = false := by
  rw [← simCorrect,g,← simCorrect,← simCorrect]
  native_decide

theorem first (k : Nat) :
    run (live (seed k)) (97+k*4) (79+2*k) (52+k) = true ∧
    forecast k (97+k*4) (79+2*k) (52+k) = false := by
  have off : run core (97+k*4) (79+2*k) (52+k) = false := by
    cases h : run core (97+k*4) (79+2*k) (52+k) with
    | false => rfl
    | true =>
      have b := coreBound _ ⟨79+2*k,52+k⟩ h
      dsimp only at b
      omega
  rw [flight,forecast,union,union,off,Bool.or_false,Bool.or_false,freeLater,
    Nat.add_comm 97,packetLater]
  simpa [shift,common] using miss

theorem fileSeed : live (cells source) = live (seed 0) := by
  have h : sameLive (distinct (cells source)) (seed 0) = true := by native_decide
  rw [← live_distinct (cells source)]
  exact sameLive_sound (distinctND _) h

theorem fileTail (t : Nat) (ht : 107 ≤ t) :
    run (live (cells source)) t = run core t := by
  rw [fileSeed]
  exact restored _ _ (by omega)

theorem verified : SuperCA.Meeting.verifyFile source certificate = true := by native_decide

theorem found : (SuperCA.Meeting.Search.solve (cells source) 64).isSome = true := by
  native_decide

theorem learned : ∃ w, SuperCA.Meeting.Search.solve (cells source) 64 = some w ∧
    SuperCA.Meeting.Sound (cells source) w ∧ SuperCA.Growth.Quadratic (live (cells source)) := by
  have h := found
  cases e : SuperCA.Meeting.Search.solve (cells source) 64 with
  | none => simp [e] at h
  | some w =>
    have a := SuperCA.Meeting.Search.sound e
    exact ⟨w,rfl,a,SuperCA.Meeting.quadratic a.accepted⟩

-- Eventual equality of whole boards transfers quadratic growth, even if
-- the histories, including the transient census, were different.
theorem transfer {a b : Board} (h : SuperCA.Growth.Quadratic a) (s : Nat)
    (eq : ∀ t : Nat, s ≤ t → run b t = run a t) : SuperCA.Growth.Quadratic b := by
  obtain ⟨T,L,U,lo,hi,e⟩ := h
  refine ⟨T+s,L,U,lo,hi,fun t ht => ?_⟩
  rw [eq t (by omega)]
  exact e t (by omega)

theorem growth (k : Nat) : SuperCA.Growth.Quadratic (live (seed k)) := by
  have h := SuperCA.Meeting.quadratic (SuperCA.Meeting.file_sound verified).accepted
  have hcore := transfer (b := core) h 107 (fun t ht => (fileTail t ht).symm)
  exact transfer hcore (107+k*4) (restored k)

theorem delayed (n : Nat) : ∃ k t : Nat, n < t ∧ SuperCA.Growth.Quadratic (live (seed k)) ∧
    (∀ j : Nat, j < t → run (live (seed k)) j = forecast k j) ∧
    run (live (seed k)) t ≠ forecast k t ∧
    ∀ j : Nat, t+10 ≤ j → run (live (seed k)) j = run core j := by
  refine ⟨n,97+n*4,by omega,growth n,equalBefore n,?_,fun j h => restored _ _ (by omega)⟩
  intro eq
  have diff := (first n).1
  rw [eq,(first n).2] at diff
  contradiction

#print axioms Annihilation.delayed
#print axioms Annihilation.first
#print axioms Annihilation.learned
#print axioms Annihilation.fileTail
#print axioms Annihilation.before
#print axioms Annihilation.restored
end Annihilation
