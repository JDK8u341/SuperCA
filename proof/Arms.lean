-- A projection argument for the regression instance. Flood a finite
-- graph on the first generation of the chart and lift every edge by
-- lattice motion. The compiler does not import these witnesses.
import Sector
set_option autoImplicit false
set_option maxHeartbeats 1800000
namespace Inside
open Space Region Region.Layer Std

def middle : P := ⟨32,32⟩
def walk (p d : P) (n : Nat) := add p (scale n (scale 2 d))
def spine (d : P) := walk middle d
def axis : List P := [⟨1,0⟩,⟨-1,0⟩,⟨0,1⟩,⟨0,-1⟩]
def follow (d p : P) :=
  locked grid.hx (ix grid p) d.x && locked grid.hy (iy grid p) d.y

def travel (d : P) : Path := ⟨middle,middle,1,d,0,false⟩

theorem invariant {d p : P} (hd : d ∈ axis) (hp : follow d p = true) (n : Nat) :
    signature n (walk p d n) = signature 0 p := by
  have ok : (travel d).ok grid (scale 2 d) = true := by
    simp only [Path.ok,travel,scale,grid,sub,add,P.ext_iff,decide_eq_true_eq]
    omega
  have zero : slope (travel d) = 0 := by
    simp only [axis,List.mem_cons,List.not_mem_nil,or_false] at hd
    rcases hd with rfl|rfl|rfl|rfl <;> decide
  have a : loc grid (scale 2 d) p 0 = p := by ext <;> simp [loc,scale,add]
  have b : loc grid (scale 2 d) p n = walk p d n := by
    ext <;> simp [loc,scale,add,sub,walk,grid]
  rw [follow,Bool.and_eq_true] at hp
  have e := pathKey (by decide) ok p 0 (by rw [a]; exact hp.1) (by rw [a]; exact hp.2) n
  simp only [a,zero,Int.mul_zero,Int.add_zero,show (travel d).stride = 1 from rfl,
    Nat.mul_one,Nat.zero_add,b] at e
  exact e

theorem solid {p : P} {m n : Nat} (hm : m ≤ n) (h : (signature m p).band = 0) :
    signature n p = signature m p := by
  simp only [signature,key] at h ⊢
  congr 1
  omega

def sockets (d : P) :=
  follow d (spine d 6) && ((List.range 7).all fun i =>
    bodyCells.contains (spine d i) && (signature 0 (spine d i)).band == 0)
theorem sockets_ok : axis.all sockets = true := by native_decide

theorem bridge {d : P} (hd : d ∈ axis) (n i : Nat) (hi : i ≤ 6+n) :
    onCell (state n) (spine d i) := by
  have good := List.all_eq_true.mp sockets_ok d hd
  simp only [sockets,Bool.and_eq_true,List.all_eq_true,List.mem_range,List.contains_iff_mem,
      beq_iff_eq] at good
  let m := min i 6
  have start := good.2 m (by unfold m; omega)
  have e : signature (i-m) (spine d i) = signature 0 (spine d m) := by
    by_cases short : i ≤ 6
    · simp [m,Nat.min_eq_left short]
    · rw [show m = 6 by unfold m; omega]
      have move : walk (spine d 6) d (i-6) = spine d i := by
        ext <;> simp only [walk,spine,add,scale,Int.natCast_sub (by omega : 6 ≤ i)] <;>
          norm_cast <;> grind
      rw [← move]
      exact invariant hd good.1 _
  have a := solid (n := n) (by unfold m; omega : i-m ≤ n)
    (show (signature (i-m) (spine d i)).band = 0 by rw [e,start.2])
  exact (split n _).mpr (.inl ((same (a.trans e)).mpr (anchor start.1)))

theorem centerAlive (n : Nat) : onCell (state n) middle := by
  simpa [spine,walk,scale,add] using bridge (d := ⟨1,0⟩) (by simp [axis]) n 0 (by omega)

def mag (a : Int) : Int := a.natAbs
theorem projPart (a x b : Int) (h : -b ≤ x ∧ x ≤ b) : a*x ≤ mag a*b := by
  by_cases e : 0 ≤ a
  · rw [show mag a = a by unfold mag; omega]
    exact Int.mul_le_mul_of_nonneg_left h.2 e
  · rw [show mag a = -a by unfold mag; omega,← Int.neg_mul_neg a x]
    exact Int.mul_le_mul_of_nonneg_left (by omega : -x ≤ b) (by omega)

def Joined (n : Nat) (h : P) (A : P → Prop) :=
  ∀ p q : P, A p → onCell (state n) q → proj h q ≤ proj h p + 2*one h → A q

theorem Joined.next {n : Nat} {h : P} {A : P → Prop} (j : Joined n h A) {p q : P}
    (a : A p) (hq : onCell (state n) q)
    (x : -2 ≤ q.x-p.x ∧ q.x-p.x ≤ 2) (y : -2 ≤ q.y-p.y ∧ q.y-p.y ≤ 2) : A q := by
  apply j p q a hq
  have u := projPart h.x _ _ x
  have v := projPart h.y _ _ y
  simp only [proj,one,mag,Int.mul_sub] at u v ⊢
  omega

theorem Joined.bridgeEnd {n : Nat} {h : P} {A : P → Prop} (j : Joined n h A)
    (mid : A middle) {d : P} (hd : d ∈ axis) : A (walk (spine d 6) d n) := by
  have e : walk (spine d 6) d n = spine d (6+n) := by
    ext <;> simp only [spine,walk,scale,add,Int.natCast_add] <;> grind
  rw [e]
  suffices ∀ i : Nat, i ≤ 6+n → A (spine d i) from this _ (Nat.le_refl _)
  intro i hi
  induction i with
  | zero => simpa [spine,walk,scale,add] using mid
  | succ i ih =>
    apply j.next (ih (by omega)) (bridge hd n (i+1) hi) <;>
      simp only [axis,List.mem_cons,List.not_mem_nil,or_false] at hd <;>
      rcases hd with rfl|rfl|rfl|rfl <;> simp [spine,walk,scale,add] <;> omega

#print axioms Inside.Joined.bridgeEnd
end Inside
