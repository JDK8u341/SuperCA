import Lattice
import Triangles
set_option autoImplicit false
set_option maxHeartbeats 1600000
namespace Region

def dir (i : Int) := if i < 0 then -1 else (1:Int)
def excess (h i : Int) := (idx i - idx (cap h i)).toNat
def offset (i : Int) (a : Nat) : Int := dir i * a

theorem splitAxis (h i : Int) (hh : 0 ≤ h) :
    idx (cap h i) ≤ h ∧ (idx (cap h i) = h ∨ excess h i = 0) ∧
    idx i = idx (cap h i) + excess h i ∧
    cap h i + offset (cap h i) (excess h i) = i := by
  unfold excess offset dir idx cap
  repeat' first | omega | split at * | simp_all

theorem joinAxis (h i : Int) (a : Nat) (hi : idx i ≤ h)
    (ha : idx i = h ∨ a = 0) :
    cap h (i + offset i a) = i ∧ idx (i + offset i a) = idx i + a := by
  unfold offset dir
  unfold idx at hi ha ⊢
  unfold cap
  repeat' first | omega | split at * | simp_all

theorem offsetInj (i : Int) (a b : Nat) (h : offset i a = offset i b) : a = b := by
  unfold offset dir at h
  split at h <;> simp_all <;> omega

-- A valid key is in the clipped rectangle. An outer diagonal must
-- have at least one free coordinate.
def good (c : Chart) (k : Key) : Bool := decide (
  idx (ix c k.base) ≤ c.hx ∧ idx (iy c k.base) ≤ c.hy ∧ 0 ≤ k.band ∧
  (k.band = 0 ∨ idx (ix c k.base) = c.hx ∨ idx (iy c k.base) = c.hy))

theorem good_spec {c : Chart} {k : Key} (h : good c k = true) :
    idx (ix c k.base) ≤ c.hx ∧ idx (iy c k.base) ≤ c.hy ∧ 0 ≤ k.band ∧
    (k.band = 0 ∨ idx (ix c k.base) = c.hx ∨ idx (iy c k.base) = c.hy) :=
  of_decide_eq_true h

theorem key_ix {c : Chart} (hc : valid c = true) (n : Nat) (p : P) :
    ix c (key c n p).base = cap c.hx (ix c p) := by
  simp only [key,move_ix hc]
  omega

theorem key_iy {c : Chart} (hc : valid c = true) (n : Nat) (p : P) :
    iy c (key c n p).base = cap c.hy (iy c p) := by
  simp only [key,move_iy hc]
  omega

theorem key_good {c : Chart} (hc : valid c = true) (n : Nat) (p : P) :
    good c (key c n p) = true := by
  have ⟨hx,hy,_⟩ := conditions hc
  have a := splitAxis c.hx (ix c p) hx
  have b := splitAxis c.hy (iy c p) hy
  apply decide_eq_true
  rw [key_ix hc,key_iy hc]
  simp only [key,Chart.pad]
  omega

def fx (c : Chart) (k : Key) := decide (idx (ix c k.base) = c.hx)
def fy (c : Chart) (k : Key) := decide (idx (iy c k.base) = c.hy)
def edge (k : Key) := decide (k.band ≠ 0)
def span0 (c : Chart) (k : Key) : Nat :=
  (c.pad + k.band - idx (ix c k.base) - idx (iy c k.base)).toNat

-- This discharges the strict positivity needed by mem_coords, including
-- the degenerate case of a diagonal with no free coordinate.
theorem span_pos {c : Chart} {k : Key} (hk : good c k = true) :
    4 ≤ span0 c k ∧ (span0 c k : Int) =
      c.pad + k.band - idx (ix c k.base) - idx (iy c k.base) := by
  have h := good_spec hk
  unfold span0 Chart.pad
  omega

def domain (c : Chart) (k : Key) (n : Nat) : List AB :=
  coords (fx c k) (fy c k) (edge k) (span0 c k + n)

theorem mem_domain {c : Chart} {k : Key} (hk : good c k = true) (n a b : Nat) :
    (a,b) ∈ domain c k n ↔
    (idx (ix c k.base) = c.hx ∨ a = 0) ∧
    (idx (iy c k.base) = c.hy ∨ b = 0) ∧
    max 0 (idx (ix c k.base) + a + (idx (iy c k.base) + b) - n - c.pad) = k.band := by
  have h := span_pos hk
  have h0 := (good_spec hk).2.2.1
  unfold domain
  rw [mem_coords _ _ _ _ _ _ (by omega)]
  simp only [fx,fy,edge,decide_eq_true_eq]
  split <;> omega

def place (c : Chart) (k : Key) (ab : AB) :=
  move c k.base (offset (ix c k.base) ab.1) (offset (iy c k.base) ab.2)

def fibre (c : Chart) (k : Key) (n : Nat) := (domain c k n).map (place c k)

theorem place_injective {c : Chart} (hc : valid c = true) (k : Key) (a b : AB)
    (h : place c k a = place c k b) : a = b := by
  have hi := congrArg (ix c) h
  have hj := congrArg (iy c) h
  simp only [place,move_ix hc,move_iy hc] at hi hj
  exact Prod.ext (offsetInj (ix c k.base) _ _ (by omega))
    (offsetInj (iy c k.base) _ _ (by omega))

theorem fibreND {c : Chart} (hc : valid c = true) (k : Key) (n : Nat) :
    (fibre c k n).Nodup :=
  mapND _ (coordsND _ _ _ _) (place_injective hc k)

theorem place_key {c : Chart} (hc : valid c = true) {k : Key} (hk : good c k = true)
    (n : Nat) (ab : AB) (ha : ab ∈ domain c k n) : key c n (place c k ab) = k := by
  obtain ⟨a,b⟩ := ab
  obtain ⟨a1,b1,bnd⟩ := (mem_domain hk n a b).mp ha
  obtain ⟨hx,hy,_⟩ := good_spec hk
  obtain ⟨ci,di⟩ := joinAxis _ _ _ hx a1
  obtain ⟨cj,dj⟩ := joinAxis _ _ _ hy b1
  simp only [place,key,move_ix hc,move_iy hc,ci,cj,di,dj,bnd,move_add]
  have cancel (s a : Int) : a + (s - (s+a)) = 0 := by omega
  rw [cancel,cancel]
  have zero : move c k.base 0 0 = k.base := by ext <;> simp [move,add,scale]
  rw [zero]

theorem in_own_fibre {c : Chart} (hc : valid c = true) (n : Nat) (p : P) :
    p ∈ fibre c (key c n p) n := by
  obtain ⟨hx,hy,_⟩ := conditions hc
  have a := splitAxis c.hx (ix c p) hx
  have b := splitAxis c.hy (iy c p) hy
  refine List.mem_map.mpr ⟨(excess c.hx (ix c p),excess c.hy (iy c p)),?_,?_⟩
  · rw [mem_domain (key_good hc n p),key_ix hc,key_iy hc]
    exact ⟨a.2.1,b.2.1,by rw [← a.2.2.1,← b.2.2.1]; rfl⟩
  · simp only [place,key_ix hc,key_iy hc]
    simp only [key,move_add]
    have cx : cap c.hx (ix c p) - ix c p +
        offset (cap c.hx (ix c p)) (excess c.hx (ix c p)) = 0 := by omega
    have cy : cap c.hy (iy c p) - iy c p +
        offset (cap c.hy (iy c p)) (excess c.hy (iy c p)) = 0 := by omega
    rw [cx,cy]
    ext <;> simp [move,add,scale]

theorem fibre_spec {c : Chart} (hc : valid c = true) {k : Key} (hk : good c k = true)
    (n : Nat) (p : P) : p ∈ fibre c k n ↔ key c n p = k := by
  constructor
  · intro h
    obtain ⟨ab,hab,rfl⟩ := List.mem_map.mp h
    exact place_key hc hk _ _ hab
  · rintro rfl
    exact in_own_fibre hc n p

#print axioms Region.fibre_spec
end Region
