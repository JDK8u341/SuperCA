-- Superposition is also possible when a site can see both parts. In
-- that case we require the Life rule to distribute at the actual patch.
import Trace
set_option autoImplicit false
set_option maxHeartbeats 1600000
namespace Region.Layer
open Space

structure Works (a b : Board) : Prop where
  disjoint : ∀ p : P, a p.x p.y = true → b p.x p.y = false
  stepEq : step (union a b) = union (step a) (step b)

theorem Apart.works {a b : Board} (h : Apart a b) : Works a b := by
  refine ⟨fun p hp => ?_,apart_step h⟩
  rcases h p with left|right
  · have off := left 0 0 (by omega) (by omega)
    simp [hp] at off
  · simpa using right 0 0 (by omega) (by omega)

theorem Works.runEq {a b : Board} (h : ∀ t : Nat, Works (run a t) (run b t))
    (t : Nat) : run (union a b) t = union (run a t) (run b t) := by
  induction t with
  | zero => rfl
  | succ t ih => rw [run,ih,(h t).stepEq]; rfl

theorem Works.count {a b : Board} {m n : Nat} (h : Works a b)
    (ha : Population a m) (hb : Population b n) : Population (union a b) (m+n) := by
  obtain ⟨xs,nd,len,hx⟩ := ha
  obtain ⟨ys,nd',len',hy⟩ := hb
  refine ⟨xs++ys,List.nodup_append.mpr ⟨nd,nd',?_⟩,by simp [len,len'],?_⟩
  · rintro p hp q hq rfl
    have off := h.disjoint p ((hx p).mpr hp)
    rw [(hy p).mpr hq] at off
    contradiction
  · intro p
    simp only [union,Bool.or_eq_true,hx p,hy p,List.mem_append]

theorem Works.bound {a b : Board} {period : Nat} {h : P} {s : Int}
    (ok : ∀ t : Nat, Works (run a t) (run b t))
    (ha : Dominated period a h s) (hb : Dominated period b h s) :
    Dominated period (union a b) h s := by
  intro r hr n p hp
  rw [Works.runEq ok,union,Bool.or_eq_true] at hp
  rcases hp with hx|hy
  · obtain ⟨q,hq,le⟩ := ha r hr n p hx
    exact ⟨q,by rw [Works.runEq ok,union,Bool.or_eq_true]; exact Or.inl hq,le⟩
  · obtain ⟨q,hq,le⟩ := hb r hr n p hy
    exact ⟨q,by rw [Works.runEq ok,union,Bool.or_eq_true]; exact Or.inr hq,le⟩

theorem Works.translate {a b : Board} (h : Works a b) (v : P) :
    Works (shift v a) (shift v b) := by
  refine ⟨fun p hp => h.disjoint (sub p v) hp,?_⟩
  rw [move_step,move_step]
  change step (shift v (union a b)) = shift v (union (step a) (step b))
  rw [move_step,h.stepEq]

def sites (p : P) : List P :=
  (List.range 3).flatMap fun (i : Nat) => (List.range 3).map fun (j : Nat) =>
    ⟨p.x+i-1,p.y+j-1⟩

theorem in_sites {p q : P} :
    q ∈ sites p ↔ (p.x-1 ≤ q.x ∧ q.x ≤ p.x+1) ∧ (p.y-1 ≤ q.y ∧ q.y ≤ p.y+1) := by
  constructor
  · intro h
    obtain ⟨i,hi,m⟩ := List.mem_flatMap.mp h
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp m
    simp only [List.mem_range] at hi hj
    dsimp only
    omega
  · intro h
    exact List.mem_flatMap.mpr ⟨(q.x-p.x+1).toNat,List.mem_range.mpr (by omega),
      List.mem_map.mpr ⟨(q.y-p.y+1).toNat,List.mem_range.mpr (by omega),
        by ext <;> dsimp only <;> omega⟩⟩

def localRule (p : P) (a b : Board) : Bool :=
  !b p.x p.y && (sites p).all fun q =>
    step (union a b) q.x q.y == (step a q.x q.y || step b q.x q.y)

theorem local_congr {p : P} {a b c : Board} (test : localRule p a b = true)
    (same : ∀ q ∈ near p, b q.x q.y = c q.x q.y) : localRule p a c = true := by
  simp only [localRule,Bool.and_eq_true,List.all_eq_true,beq_iff_eq] at test ⊢
  refine ⟨by rw [← same p (mem_near (by omega) (by omega))]; exact test.1,fun q hq => ?_⟩
  have dist := in_sites.mp hq
  have patch (i j : Int) (hx : -1 ≤ i ∧ i ≤ 1) (hy : -1 ≤ j ∧ j ≤ 1) :
      b (q.x+i) (q.y+j) = c (q.x+i) (q.y+j) :=
    same ⟨q.x+i,q.y+j⟩ (mem_near (by dsimp; omega) (by dsimp; omega))
  have left := stepCongr (union a b) (union a c) q q (fun i j hi hj => by
    rw [union,union,patch i j hi hj])
  rw [← left,← stepCongr b c q q patch]
  exact test.2 q hq

theorem local_sound {xs : List P} {b : Board}
    (h : ∀ p ∈ xs, localRule p (live xs) b = true) : Works (live xs) b := by
  simp only [localRule,Bool.and_eq_true,Bool.not_eq_true',List.all_eq_true,beq_iff_eq] at h
  refine ⟨fun p hp => (h p ((live_spec xs p).mp hp)).1,?_⟩
  funext x y
  let q : P := ⟨x,y⟩
  by_cases hit : ∃ p ∈ xs, q ∈ sites p
  · obtain ⟨p,hp,see⟩ := hit
    exact (h p hp).2 q see
  · have empty : EmptyAt (live xs) q := by
      intro i j hi hj
      cases e : live xs (q.x+i) (q.y+j) with
      | false => rfl
      | true =>
        exact False.elim (hit ⟨⟨q.x+i,q.y+j⟩,(live_spec _ _).mp e,
          in_sites.mpr (by dsimp; omega)⟩)
    change step _ q.x q.y = (step (live xs) q.x q.y || step b q.x q.y)
    rw [step_empty empty,Bool.false_or]
    apply stepCongr _ _ q q
    intro i j hi hj
    rw [union,empty i j hi hj,Bool.false_or]

#print axioms Region.Layer.local_sound
end Region.Layer
