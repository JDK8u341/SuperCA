import WedgeTiles
import CompoundTiles
set_option autoImplicit false
set_option maxHeartbeats 2100000
namespace Region.Output
open Band Band.Road Space

def stripe (m : Model) (q : P) (n : Nat) :=
  let f := m.plan
  let z := m.grid.tile q
  match source z.2 f.vert with
  | none => []
  | some s => graded q (scale f.a m.grid.u) m.grid s (Band.bump f z.1) n

theorem stripe_ok (m : Model) (q : P) (n : Nat) :
    Encodes (stripe m q n)
      ((middle m.plan n (m.grid.tile q).1 (m.grid.tile q).2).map (fromTile m.grid q)) := by
  let f := m.plan
  let x := (m.grid.tile q).1
  let y := (m.grid.tile q).2
  cases h : source (m.grid.tile q).2 m.plan.vert with
  | none =>
    have e (r : Nat) : m.plan.vert.inv r (m.grid.tile q).2 = [] := by rw [pos_eq,h]; rfl
    have nil : middle f n x y = [] := by
      apply List.eq_nil_of_length_eq_zero
      simp only [middle,List.length_flatMap,y,f,e,List.length_map,List.length_nil]
      have zero (ks : List Nat) : (ks.map (fun _ => (0 : Nat))).sum = 0 := by
        induction ks <;> simp_all only [List.map_nil,List.sum_nil,List.map_cons,List.sum_cons,Nat.zero_add]
      exact zero _
    simp only [stripe,h,Encodes]
    change size [] = ((middle f n x y).map _).length ∧ ((middle f n x y).map _) ⊆ _
    simp [nil,size]
  | some s =>
    have e (r : Nat) : m.plan.vert.inv r (m.grid.tile q).2 = s.positions (m.grid.tile q).2 r := by
      rw [pos_eq,h]; rfl
    constructor
    · simp only [stripe,h,graded_len,middle,List.length_map,List.length_flatMap,e,ps_len]
    · intro p hp
      obtain ⟨ij,atIJ,rfl⟩ := List.mem_map.mp hp
      obtain ⟨r,hr,atR⟩ := List.mem_flatMap.mp atIJ
      obtain ⟨z,hz,rfl⟩ := List.mem_map.mp atR
      rw [e r] at hz
      obtain ⟨j,hj,rfl⟩ := ps_mem hz
      simp only [stripe,h,fromTile,column]
      rw [show x+((n:Int)-r)*f.a-x=((n:Int)-r)*f.a by omega,
          show y+(r:Int)*s.speed+j*s.step-y=r*s.speed+j*s.step by omega]
      exact graded_hit q m.plan.a m.grid s _ _ r j (List.mem_range.mp hr) hj

def terms (m : Model) (q : P) (n : Nat) :=
  let z := m.grid.tile q
  if z.1 < m.plan.cut-2 then cart m.grid q m.plan.left m.plan.vert n
  else if z.1 < m.plan.cut then []
  else if z.1 < m.plan.cut+m.plan.a then stripe m q n
  else cart m.grid q m.plan.right (.last 0) n

theorem terms_ok (m : Model) (q : P) (n : Nat) :
    Encodes (terms m q n) (points m q n) := by
  simp only [terms,points,tiles]
  split
  · exact cart_ok _ _ _ _ _
  split
  · simp [Encodes,size]
  split
  · exact stripe_ok m q n
  · simpa only [inv,Int.mul_zero,Int.add_zero] using
      cart_ok m.grid q m.plan.right (.last 0) n

theorem concat {α : Type} {enc : α → List Output.Tile} {pts : α → List P}
    (h : ∀ a, Encodes (enc a) (pts a)) (xs : List α) :
    Encodes (xs.flatMap enc) (xs.flatMap pts) := by
  induction xs with
  | nil => simp [Encodes,size]
  | cons q qs ih =>
    rw [List.flatMap_cons,List.flatMap_cons]
    refine ⟨by rw [size_append,List.length_append,(h q).1,ih.1],?_⟩
    intro p hp
    simp only [cellsOf,List.flatMap_append,List.mem_append]
    exact (List.mem_append.mp hp).imp (fun a => (h q).2 a) (fun b => ih.2 b)

def band (m : Model) (xs : List P) (n : Nat) := xs.flatMap fun q => terms m q n

theorem band_encodes (m : Model) (xs : List P) (n : Nat) :
    Encodes (band m xs n) (Band.expand m xs n) :=
  concat (fun q => terms_ok m q n) xs

theorem band_ok {m : Model} (hm : m.ok = true) {xs : List P} (nd : xs.Nodup) (n : Nat) :
    Covers (band m xs n) (Band.decode m xs n) := by
  obtain ⟨len,sub⟩ := band_encodes m xs n
  apply covers _ (Band.counts hm nd n)
  rw [← expandLen]
  refine ⟨len,?_⟩
  intro p hp
  apply sub
  rw [Band.mem_expand hm]
  exact (live_spec _ (basePoint m n p)).mp hp

#print axioms Region.Output.band_ok
end Region.Output
