-- Sparse changes of a contact neighborhood along a locked lattice ray.
-- Check a clipped affine band exactly, including jumps over band zero.
import PathExact
set_option autoImplicit false
set_option maxHeartbeats 1700000
namespace Region.Layer
open Space

-- First value on the other side of the clipping boundary. A candidate
-- may lie outside the ray. Checking a redundant point is harmless.
def crossing (z a : Int) : Nat :=
  if 0 < a then ((-z)/a+1).toNat else ((z-1)/(-a)+1).toNat

theorem no_crossing {z a : Int} {k : Nat} (ne : k+1 ≠ crossing z a) :
    z+k*a ≤ 0 ↔ z+((k+1:Nat):Int)*a ≤ 0 := by
  simp only [Int.natCast_succ,Int.add_mul,Int.one_mul]
  constructor
  · intro left
    by_cases right : z+(k*a+a) ≤ 0
    · exact right
    have ha : 0 < a := by omega
    have eq : (-z)/a = k := (Int.ediv_eq_iff_of_pos ha).mpr (by omega)
    rw [crossing,ite_eq_left ha,eq] at ne
    omega
  · intro right
    by_cases left : z+k*a ≤ 0
    · exact left
    have ha : 0 < -a := by omega
    have eq : (z-1)/(-a) = k := by
      apply (Int.ediv_eq_iff_of_pos ha).mpr
      rw [Int.mul_neg]; omega
    rw [crossing,ite_eq_right (by omega : ¬ 0 < a),eq] at ne
    omega

def visits (q : P) (z a : Int) (e : Key) : List Nat :=
  if e.base == q && decide (0 < e.band) && hits z a e.band then
    let t := ((e.band-z)/a).toNat
    [t,t+1]
  else []

def changes (q : P) (z a : Int) (ks : List Key) : List Nat :=
  if a = 0 then [] else crossing z a :: ks.flatMap (visits q z a)

theorem includes_visit {q : P} {z a : Int} {ks : List Key} {k : Nat}
    (na : a ≠ 0) (pos : 0 < z+k*a)
    (mem : (⟨q,max 0 (z+k*a)⟩ : Key) ∈ ks) :
    k ∈ changes q z a ks ∧ k+1 ∈ changes q z a ks := by
  rw [changes,ite_eq_right na]
  have visit := hits_of_eq (b := z) (slope := a) (Int.natCast_nonneg k) rfl
  have eq : visits q z a ⟨q,max 0 (z+k*a)⟩ = [k,k+1] := by
    simp [visits,visit,show 0 < max 0 (z+k*a) by omega,
      show max 0 (z+k*a)-z=k*a by omega,Int.mul_ediv_cancel _ na]
  exact ⟨List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨_,mem,by rw [eq]; simp⟩),
    List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨_,mem,by rw [eq]; simp⟩)⟩

theorem no_change {q : P} {z a : Int} {ks : List Key} {k : Nat}
    (skip : k+1 ∉ changes q z a ks) :
    (⟨q,max 0 (z+k*a)⟩ : Key) ∈ ks ↔
      (⟨q,max 0 (z+((k+1:Nat):Int)*a)⟩ : Key) ∈ ks := by
  by_cases na : a = 0
  · simp [na]
  have cut := no_crossing (z := z) (a := a) (k := k)
    (fun eq => skip (by rw [changes,ite_eq_right na]; exact List.mem_cons.mpr (Or.inl eq)))
  by_cases bulk : z+k*a ≤ 0
  · have right := cut.mp bulk
    rw [show max 0 (z+k*a) = 0 by omega,
      show max 0 (z+((k+1:Nat):Int)*a) = 0 by omega]
  constructor
  · intro yes
    exact False.elim (skip (includes_visit na (by omega) yes).2)
  · intro yes
    exact False.elim (skip (includes_visit na (by omega) yes).1)

def chartTimes (s : Path) (c : Chart) (v q : P) (ks : List Key) : List Nat :=
  if slope s = 0 then [] else
    (List.range s.stride).flatMap fun i =>
      let m := s.lead+i
      let p := loc c v q m
      (changes (key c m p).base (bandIndex c p m) (slope s) ks).map
        fun k => m+k*s.stride

theorem lookup_mem (phases : Nat → List Key) (r : Nat) (x : Key) :
    dictionary phases r x = true ↔ x ∈ phases r := by
  simp [dictionary]

theorem chart_same {s : Path} {c : Chart} {v q : P} (hc : valid c = true)
    (hs : s.ok c v = true) (ready : Ready s c v q)
    {i : Nat} (hi : i < s.stride) (k : Nat) (phases : Nat → List Key) (r : Nat)
    (skip : s.lead+i+(k+1)*s.stride ∉ chartTimes s c v q (phases r)) :
    let m := s.lead+i
    let n := m+k*s.stride
    let u := m+(k+1)*s.stride
    dictionary phases r (key c n (loc c v q n)) =
      dictionary phases r (key c u (loc c v q u)) := by
  dsimp only
  have lock := ready i hi
  rw [pathKey hc hs q _ lock.1 lock.2 k,pathKey hc hs q _ lock.1 lock.2 (k+1)]
  by_cases flat : slope s = 0
  · simp [flat]
  rw [Bool.eq_iff_iff,lookup_mem,lookup_mem]
  apply no_change
  intro hit
  rw [chartTimes,ite_eq_right flat] at skip
  exact skip (List.mem_flatMap.mpr ⟨i,List.mem_range.mpr hi,List.mem_map.mpr ⟨k+1,hit,rfl⟩⟩)


-- Two finite translations at different velocities can meet at most
-- once at any one site. Include the departure one stride later too.
def encounter (stride : Nat) (q v d p : P) : List Nat :=
  if meet q v p d then
    let a := sub v d
    let b := sub p q
    let n := (if a.x ≠ 0 then b.x/a.x else b.y/a.y).toNat
    [n,n+stride]
  else []

def layerTimes (stride : Nat) (q v d : P) (pts : List P) : List Nat :=
  if v = d then [] else pts.flatMap (encounter stride q v d)

theorem includes_meeting {stride : Nat} {q v d : P} {pts : List P} (diff : v ≠ d)
    {n : Nat} (here : sub (add q (scale n v)) (scale n d) ∈ pts) :
    n ∈ layerTimes stride q v d pts ∧ n+stride ∈ layerTimes stride q v d pts := by
  let p := sub (add q (scale n v)) (scale n d)
  have eq : sub p q = scale n (sub v d) := by
    ext <;> simp only [p,sub,add,scale] <;> grind
  have found : encounter stride q v d p = [n,n+stride] := by
    rw [encounter,ite_eq_left (met (n := n) (p := p) rfl),eq]
    by_cases x : (sub v d).x ≠ 0
    · simp [scale,x,Int.mul_ediv_cancel _ x]
    · have y : (sub v d).y ≠ 0 := by
        intro hi
        apply diff
        simp only [sub] at x hi
        ext <;> omega
      simp [scale,x,Int.mul_ediv_cancel _ y]
  rw [layerTimes,ite_eq_right diff]
  exact ⟨List.mem_flatMap.mpr ⟨p,here,by rw [found];simp⟩,
    List.mem_flatMap.mpr ⟨p,here,by rw [found];simp⟩⟩

theorem layer_same {stride n : Nat} {q v d : P} {pts : List P}
    (skip : n+stride ∉ layerTimes stride q v d pts) :
    let site := fun t : Nat => sub (add q (scale t v)) (scale t d)
    live pts (site n).x (site n).y = live pts (site (n+stride)).x (site (n+stride)).y := by
  by_cases eq : v = d
  · simp [eq,sub,add]
  intro site
  rw [Bool.eq_iff_iff,live_spec _ (site n),live_spec _ (site (n+stride))]
  exact ⟨fun h => False.elim (skip (includes_meeting eq h).2),
    fun h => False.elim (skip (includes_meeting eq h).1)⟩

#print axioms Region.Layer.chart_same
#print axioms Region.Layer.layer_same
end Region.Layer
