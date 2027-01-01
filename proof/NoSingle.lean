import Corridor
set_option autoImplicit false
set_option maxHeartbeats 1800000
namespace Region.Corridor
open Space Layer

-- Even arbitrary infinite lookup tables cannot hide additional active
-- keys. Any key used later was already attained in cycle zero.
theorem from_chart {xs : List P} (h : HasChart (live xs)) :
    Nonempty (Representation (live xs)) := by
  obtain ⟨c,p,s,f,hc,hp,act⟩ := h
  have early (q : P) : q ∈ simulate xs s ↔ f 0 (key c 0 q) = true := by
    have start := act 0
    rw [Nat.add_zero] at start
    rw [← live_spec,simCorrect,start]
    simp [frame,worldKey,relative,sub,scale]
  refine ⟨⟨c,s,p,learn c (simulate xs s),[],hc,hp,learnCorrect hc _,?_⟩⟩
  intro n q
  have zero : cone c ⟨0,0⟩ 0 = true := by simp [cone,proj]
  obtain ⟨z,e,_⟩ := boundedKey hc _ zero n q
  simp only [onCell,act,frame,worldKey,relative,Nat.mul_mod_left,Nat.mul_div_cancel _ hp,
    show (⟨q.x,q.y⟩ : P) = q from rfl,learn,mem_distinct,List.mem_map,
    List.not_mem_nil,false_and,exists_false,or_false]
  constructor
  · exact fun v => ⟨z,(early z).mpr (e ▸ v),e.symm⟩
  · rintro ⟨k,hk,eq⟩
    rw [← eq]
    exact (early k).mp hk

theorem from_layers {xs : List P} {w : Layer.Pack} (h : Layer.verify xs w = true) :
    Nonempty (Representation (live xs)) := by
  let seed := Layer.root xs w
  let rest := core seed w.cuts
  have ok : Layer.test w.body seed w.cuts = true := h
  have good : Region.verify rest w.body = true := core_ok ok
  have hc := (Region.verified good).chart
  have hp := (Region.verified good).positive
  refine ⟨⟨w.body.c,w.w.start,w.body.period,ph rest w.body 0,fleet seed w.cuts,
    hc,hp,learnCorrect hc _,?_⟩⟩
  intro n q
  have eq := (Layer.verified h).board 0 hp n
  rw [Nat.zero_add] at eq
  rw [run_add,← simCorrect xs w.w.start,show simulate xs w.w.start = seed from rfl,eq,
    splitCycle ok]
  refine or_congr ?_ Iff.rfl
  have coreEq := bodyForm good rfl hp n q
  rw [Nat.zero_add] at coreEq
  change run (live rest) (n*w.body.period) q.x q.y = true ↔ _
  rw [coreEq,dictionary,List.any_eq_true]
  simp only [decide_eq_true_eq]
  constructor
  · rintro ⟨a,ha,eq⟩
    exact eq.symm ▸ ha
  · exact fun ha => ⟨_,ha,rfl⟩

theorem excludes {xs : List P} {h : P} (g : Opens (live xs) h) (l : Rich (live xs) h)
    (r : Rich (live xs) (opposite h)) :
    (¬ HasChart (live xs)) ∧ ∀ w : Layer.Pack, Layer.verify xs w ≠ true := by
  constructor
  · intro chart
    obtain ⟨a⟩ := from_chart chart
    exact impossible g l r a
  · intro w ok
    obtain ⟨a⟩ := from_layers ok
    exact impossible g l r a

#print axioms Region.Corridor.excludes
end Region.Corridor
