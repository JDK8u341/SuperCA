-- A translating integer lattice and its clipping map. No fixture data.
set_option autoImplicit false
set_option maxHeartbeats 1600000
namespace Region

@[ext] structure P where
  x : Int
  y : Int
  deriving DecidableEq, Repr, Hashable, Inhabited

def add (a b : P) : P := ⟨a.x+b.x, a.y+b.y⟩
def sub (a b : P) : P := ⟨a.x-b.x, a.y-b.y⟩
def scale (k : Int) (a : P) : P := ⟨k*a.x, k*a.y⟩
def det (a b : P) : Int := a.x*b.y - a.y*b.x
def one (a : P) : Int := (a.x.natAbs:Int) + a.y.natAbs

structure Chart where
  origin : P
  u : P
  v : P
  drift : P
  hx : Int
  hy : Int
  deriving Repr, Inhabited

def Chart.d (c : Chart) := det c.u c.v
def Chart.pad (c : Chart) := c.hx + c.hy + 4
def valid (c : Chart) : Bool := decide (
  0 ≤ c.hx ∧ 0 ≤ c.hy ∧ 0 < c.d ∧ one c.u ≤ c.d ∧ one c.v ≤ c.d ∧
  -c.d ≤ det c.drift c.v ∧ det c.drift c.v ≤ c.d ∧
  -c.d ≤ det c.u c.drift ∧ det c.u c.drift ≤ c.d)

theorem conditions {c : Chart} (h : valid c = true) :
    0 ≤ c.hx ∧ 0 ≤ c.hy ∧ 0 < c.d ∧ one c.u ≤ c.d ∧ one c.v ≤ c.d ∧
    -c.d ≤ det c.drift c.v ∧ det c.drift c.v ≤ c.d ∧
    -c.d ≤ det c.u c.drift ∧ det c.u c.drift ≤ c.d :=
  of_decide_eq_true h

def ix (c : Chart) (p : P) := det (sub p c.origin) c.v / c.d
def iy (c : Chart) (p : P) := det c.u (sub p c.origin) / c.d
def move (c : Chart) (p : P) (a b : Int) : P :=
  add (add p (scale a c.u)) (scale b c.v)
def idx (i : Int) := if i < 0 then -1-i else i
def cap (h i : Int) := max (-1-h) (min h i)

@[ext] structure Key where
  base : P
  band : Int
  deriving DecidableEq, Hashable, Repr, Inhabited

-- The point p here is in the moving frame, i.e. after subtracting n * drift.
def key (c : Chart) (n : Int) (p : P) : Key :=
  let i := ix c p
  let j := iy c p
  ⟨move c p (cap c.hx i - i) (cap c.hy j - j),
   max 0 (idx i + idx j - n - c.pad)⟩

theorem move_add (c : Chart) (p : P) (a b s t : Int) :
    move c (move c p a b) s t = move c p (a+s) (b+t) := by
  ext <;> simp only [move,add,scale] <;> grind

theorem move_ix {c : Chart} (hc : valid c = true) (p : P) (a b : Int) :
    ix c (move c p a b) = ix c p + a := by
  have hd := (conditions hc).2.2.1
  have h : det (sub (move c p a b) c.origin) c.v =
      det (sub p c.origin) c.v + a*c.d := by
    simp only [move,add,sub,det,scale,Chart.d]
    grind
  unfold ix
  rw [h,Int.add_mul_ediv_right _ _ (by omega)]

theorem move_iy {c : Chart} (hc : valid c = true) (p : P) (a b : Int) :
    iy c (move c p a b) = iy c p + b := by
  have hd := (conditions hc).2.2.1
  have h : det c.u (sub (move c p a b) c.origin) =
      det c.u (sub p c.origin) + b*c.d := by
    simp only [move,add,sub,det,scale,Chart.d]
    grind
  unfold iy
  rw [h,Int.add_mul_ediv_right _ _ (by omega)]

def Near (a b : Int) := a-1 ≤ b ∧ b ≤ a+1
def Close (c : Chart) (p q : P) :=
  Near (ix c p) (ix c q) ∧ Near (iy c p) (iy c q)

theorem divNear (s t d : Int) (hd : 0 < d) (h : -d ≤ t-s ∧ t-s ≤ d) :
    Near (s/d) (t/d) := by
  have lo := Int.ediv_mul_le s (by omega : d ≠ 0)
  have hi := Int.lt_ediv_add_one_mul_self s hd
  unfold Near
  rw [Int.le_ediv_iff_mul_le hd,Int.ediv_le_iff_le_mul hd]
  rw [Int.sub_mul,Int.one_mul]
  omega

theorem nearOfDet {c : Chart} (hc : valid c = true) (p q : P)
    (hi : -c.d ≤ det (sub q p) c.v ∧ det (sub q p) c.v ≤ c.d)
    (hj : -c.d ≤ det c.u (sub q p) ∧ det c.u (sub q p) ≤ c.d) :
    Close c p q := by
  have hd := (conditions hc).2.2.1
  constructor
  · apply divNear _ _ _ hd
    rw [show det (sub q c.origin) c.v - det (sub p c.origin) c.v =
        det (sub q p) c.v by simp only [sub,det]; grind]
    exact hi
  · apply divNear _ _ _ hd
    rw [show det c.u (sub q c.origin) - det c.u (sub p c.origin) =
        det c.u (sub q p) by simp only [sub,det]; grind]
    exact hj

theorem unitDet (u v : P) (hx : -1 ≤ u.x ∧ u.x ≤ 1) (hy : -1 ≤ u.y ∧ u.y ≤ 1) :
    -one v ≤ det u v ∧ det u v ≤ one v := by
  have ax : u.x = -1 ∨ u.x = 0 ∨ u.x = 1 := by omega
  have ay : u.y = -1 ∨ u.y = 0 ∨ u.y = 1 := by omega
  unfold one det
  rcases ax with hx'|hx'|hx' <;> rcases ay with hy'|hy'|hy' <;>
    simp [hx',hy'] <;> omega

theorem closeUnit {c : Chart} (hc : valid c = true) (p e : P)
    (hx : -1 ≤ e.x ∧ e.x ≤ 1) (hy : -1 ≤ e.y ∧ e.y ≤ 1) :
    Close c p (add p e) := by
  have eq : sub (add p e) p = e := by ext <;> simp [sub,add] <;> omega
  obtain ⟨_,_,_,hu,hv,_⟩ := conditions hc
  apply nearOfDet hc
  · rw [eq]
    have := unitDet e c.v hx hy
    omega
  · rw [eq,show det c.u e = -det e c.u by unfold det; grind]
    have := unitDet e c.u hx hy
    omega

theorem closeWrap {c : Chart} (hc : valid c = true) (p : P) (n m : Int)
    (h : n ≤ m ∧ m ≤ n+1) :
    Close c (sub p (scale n c.drift)) (sub p (scale m c.drift)) := by
  obtain ⟨_,_,hd,_,_,hu,hu',hv,hv'⟩ := conditions hc
  have eq : m = n ∨ m = n+1 := by omega
  rcases eq with rfl|rfl
  · unfold Close Near; omega
  · have e : sub (sub p (scale (n+1) c.drift)) (sub p (scale n c.drift)) =
        scale (-1) c.drift := by ext <;> simp [sub,scale] <;> grind
    apply nearOfDet hc
    · rw [e,show det (scale (-1) c.drift) c.v = -det c.drift c.v by
          simp only [scale,det]; grind]
      omega
    · rw [e,show det c.u (scale (-1) c.drift) = -det c.u c.drift by
          simp only [scale,det]; grind]
      omega

-- A center chooses a *single* inward translation for its entire patch.
theorem farAxis (h i : Int) (hh : 0 ≤ h) (hi : h+2 ≤ idx i) :
    ∃ a : Int, ∀ k : Int, Near i k →
      cap h (k+a) = cap h k ∧ idx (k+a) = idx k - 1 := by
  refine ⟨if i < 0 then 1 else -1,?_⟩
  intro k hk
  unfold Near at hk
  unfold idx at hi
  unfold cap idx
  repeat' first | omega | split

theorem smallAxis (h i k : Int) (hi : idx i < h+2) (hk : Near i k) :
    idx k ≤ h+2 := by
  unfold Near at hk
  unfold idx at *
  repeat' first | omega | split at *

theorem pull {c : Chart} (hc : valid c = true) (p : P) :
    ∃ a b : Int, ∀ q : P, Close c p q → ∀ n : Int, 0 ≤ n →
      key c (n+1) q = key c n (move c q a b) := by
  obtain ⟨hx,hy,_⟩ := conditions hc
  by_cases largeX : c.hx+2 ≤ idx (ix c p)
  · obtain ⟨a,ha⟩ := farAxis _ _ hx largeX
    refine ⟨a,0,?_⟩
    intro q hq n _
    have ⟨hcap,hidx⟩ := ha _ hq.1
    simp only [key,move_ix hc,move_iy hc,Int.add_zero,hcap,hidx,move_add,Int.zero_add]
    congr 1
    · congr 1; omega
    · omega
  by_cases largeY : c.hy+2 ≤ idx (iy c p)
  · obtain ⟨b,hb⟩ := farAxis _ _ hy largeY
    refine ⟨0,b,?_⟩
    intro q hq n _
    have ⟨hcap,hidx⟩ := hb _ hq.2
    simp only [key,move_ix hc,move_iy hc,Int.add_zero,hcap,hidx,move_add,Int.zero_add]
    congr 1
    · congr 1; omega
    · omega
  · refine ⟨0,0,?_⟩
    intro q hq n hn
    have h1 := smallAxis c.hx (ix c p) _ (by omega) hq.1
    have h2 := smallAxis c.hy (iy c p) _ (by omega) hq.2
    simp only [key,move_ix hc,move_iy hc,Int.add_zero,move_add,Int.zero_add,Chart.pad]
    congr 1
    omega

end Region
