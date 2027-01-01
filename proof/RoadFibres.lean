import Road
import Triangles
set_option autoImplicit false
set_option maxHeartbeats 1800000
namespace Region.Band.Road

-- The fibres of one insertion are an arithmetic progression. The leading
-- end travels at v and the trailing end at w. The base overlap can already
-- contain more than one copy of the motif.
def repeats (v w c e x : Int) (n : Nat) : List Int :=
  (List.range (n+((c+(w-v)+e-1-x)/(w-v)).toNat+1)).map
    fun i : Nat => x + n*v + (i:Int)*(w-v)

def inv (n : Nat) (x : Int) : Road → List Int
  | last v => [x+n*v]
  | gap v c e tail =>
    if x < c then [x+n*v]
    else if x < c+(tail.speed-v) then repeats v tail.speed c e x n
    else if x < c+(tail.speed-v)+e then []
    else inv n x tail

theorem repeatsND (v w c e x : Int) (n : Nat) (hv : v < w) :
    (repeats v w c e x n).Nodup := by
  apply mapND _ List.nodup_range
  intro a b h
  have mul : ((a:Int)-b)*(w-v) = 0 := by rw [Int.sub_mul]; omega
  have := (Int.mul_eq_zero.mp mul).resolve_right (by omega)
  omega

theorem invND {r : Road} {s : Int} (h : ok s r = true) (n : Nat) (x : Int) :
    (inv n x r).Nodup := by
  induction r with
  | last => simp [inv]
  | gap v c e tail ih =>
    simp only [ok,Bool.and_eq_true,decide_eq_true_eq] at h
    simp only [inv]
    split
    · simp
    split
    · exact repeatsND _ _ _ _ _ _ h.1.1.1
    split
    · simp
    · exact ih h.2

theorem repeats_spec {v w c e x z : Int} (n : Nat) (hv : v < w) (he : 0 ≤ e)
    (hx : c ≤ x ∧ x < c+(w-v)) :
    z ∈ repeats v w c e x n ↔
      c+n*v ≤ z ∧ z < c+(w-v)+e+n*w ∧ c+(z-n*v-c)%(w-v) = x := by
  let d := w-v
  let b := c+d+e-1-x
  have hd : 0 < d := by unfold d; omega
  have hb : 0 ≤ b := by unfold b d; omega
  have hn := Int.natCast_nonneg n
  have div := Int.ediv_nonneg hb (by omega : 0 ≤ d)
  have splitv : (n:Int)*w = n*v + n*d := by unfold d; grind
  change z ∈ (List.range (n+(b/d).toNat+1)).map (fun i : Nat => x + n*v + (i:Int)*d) ↔
      c+n*v ≤ z ∧ z < c+d+e+n*w ∧ c+(z-n*v-c)%d = x
  constructor
  · intro hz
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hz
    rw [List.mem_range] at hi
    have li : (i:Int)-n ≤ b/d := by omega
    rw [Int.le_ediv_iff_mul_le hd,Int.sub_mul] at li
    have nonneg := Int.mul_nonneg (Int.natCast_nonneg i) (by omega : 0 ≤ d)
    have mx : 0 ≤ x-c ∧ x-c < d := by unfold d; omega
    have eq : x+(n:Int)*v+i*d-n*v-c = x-c+i*d := by omega
    rw [eq,Int.add_mul_emod_self_right,Int.emod_eq_of_lt mx.1 mx.2]
    unfold b at li
    omega
  · rintro ⟨lo,hi,hx'⟩
    let q := z-n*v-c
    have hq : 0 ≤ q := by unfold q; omega
    have divq := Int.ediv_nonneg hq (by omega : 0 ≤ d)
    have eq : x+n*v+q/d*d = z := by
      have a := Int.emod_add_mul_ediv q d
      rw [Int.mul_comm d] at a
      unfold q at *
      omega
    have u : q/d-n ≤ b/d := by
      rw [Int.le_ediv_iff_mul_le hd,Int.sub_mul]
      unfold b
      omega
    refine List.mem_map.mpr ⟨(q/d).toNat,List.mem_range.mpr (by omega),?_⟩
    rw [show ((q/d).toNat:Int) = q/d by omega,eq]

theorem begins {r : Road} {b k z : Int} {s : Int} (h : ok s r = true)
    (first : starts b r = true) (hz : b+k*r.speed ≤ z) : b ≤ fold k z r := by
  induction r generalizing b with
  | last v => simp only [speed] at hz; simp only [fold]; omega
  | gap v c e tail ih =>
    simp only [ok,Bool.and_eq_true,decide_eq_true_eq] at h
    simp only [starts,decide_eq_true_eq] at first
    have hv := h.1.1.1
    simp only [speed] at hz
    simp only [fold]
    split
    · omega
    split
    · have := Int.emod_nonneg (z-k*v-c) (by omega : tail.speed-v ≠ 0)
      omega
    · have hh := ih h.2 h.1.2 (by omega)
      omega

theorem before {r : Road} {b k z : Int} (first : starts b r = true) (hz : z < b+k*r.speed) :
    fold k z r = z-k*r.speed := by
  cases r with
  | last => rfl
  | gap v c e tail =>
    simp only [starts,decide_eq_true_eq] at first
    change z < b+k*v at hz
    rw [fold,ite_eq_left (by omega)]
    rfl

theorem inv_spec {r : Road} {s : Int} (hr : ok s r = true)
    (n : Nat) (x z : Int) : z ∈ inv n x r ↔ fold n z r = x := by
  induction r with
  | last v => simp only [inv,List.mem_singleton,fold]; omega
  | gap v c e tail ih =>
    simp only [ok,Bool.and_eq_true,decide_eq_true_eq] at hr
    obtain ⟨⟨⟨hv,he,_⟩,first⟩,htail⟩ := hr
    have hl := Int.mul_le_mul_of_nonneg_left (Int.le_of_lt hv) (Int.natCast_nonneg n)
    have ia := Int.emod_nonneg (z-n*v-c) (by omega : tail.speed-v ≠ 0)
    have ib := Int.emod_lt_of_pos (z-n*v-c) (by omega : 0 < tail.speed-v)
    have upper : (c+(tail.speed-v)+e ≤ fold n z tail) ↔
        c+(tail.speed-v)+e+n*tail.speed ≤ z := by
      constructor
      · intro h
        by_cases lower : z < c+(tail.speed-v)+e+n*tail.speed
        · rw [before first lower] at h
          omega
        · omega
      · exact begins htail first
    simp only [inv,fold]
    split
    · rw [List.mem_singleton]
      repeat' first | omega | split
    split
    · rw [repeats_spec n hv (by omega) (by omega)]
      repeat' first | omega | split
    split
    · simp only [List.not_mem_nil,false_iff]
      repeat' first | omega | split
    · rw [ih htail]
      repeat' first | omega | split

theorem invLen (r : Road) (x : Int) (n : Nat) :
    (inv n x r).length = (inv 0 x r).length +
      n*((inv 1 x r).length - (inv 0 x r).length) ∧
    (inv 0 x r).length ≤ (inv 1 x r).length := by
  induction r with
  | last v => simp [inv]
  | gap v c e tail ih =>
    simp only [inv]
    split
    · simp
    split
    · simp only [repeats,List.length_map,List.length_range]
      rw [show ∀ a : Nat, (1+a+1)-(0+a+1)=1 by omega,Nat.mul_one]
      omega
    split
    · simp
    · exact ih

theorem normalized {r : Road} {s : Int} (hr : ok s r = true)
    (n : Nat) (z : Int) : fold 0 (fold n z r) r = fold n z r := by
  let x := fold n z r
  have hz : z ∈ inv n x r := (inv_spec hr n x z).mpr rfl
  suffices ∀ w : Int, z ∈ inv n w r → fold 0 w r = w by exact this x hz
  clear hz x
  intro w
  induction r with
  | last v => simp [fold]
  | gap v c e tail ih =>
    simp only [ok,Bool.and_eq_true,decide_eq_true_eq] at hr
    obtain ⟨⟨⟨hv,he,_⟩,_⟩,htail⟩ := hr
    simp only [inv,fold,Int.zero_mul,Int.add_zero,Int.sub_zero]
    split
    · simp
    split
    · rw [ite_eq_left (by omega),Int.emod_eq_of_lt (by omega) (by omega)]
      omega
    split
    · simp
    · exact ih htail

#print axioms Region.Band.Road.inv_spec
end Region.Band.Road
