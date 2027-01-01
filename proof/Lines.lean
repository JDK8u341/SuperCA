set_option autoImplicit false
set_option maxHeartbeats 800000
namespace Space

-- Every arithmetic progression of points, even an infinite two-sided
-- progression, is contained in a line. Singletons are allowed too.
structure Line where
  a : Int
  b : Int
  c : Int
  proper : a ≠ 0 ∨ b ≠ 0

abbrev Line.on (l : Line) (x y : Int) := l.a*x + l.b*y = l.c
def hit (m : Int) (l : Line) (i : Nat) : Bool :=
  decide (l.on (2*((i:Int)-m)) (((i:Int)-m)*((i:Int)-m)))

private theorem slope (l : Line) (u v : Int) (hu : l.on (2*u) (u*u))
    (hv : l.on (2*v) (v*v)) (hne : u ≠ v) :
    2*l.a + l.b*(u+v) = 0 := by
  unfold Line.on at hu hv
  have h : (u-v)*(2*l.a+l.b*(u+v)) = 0 := by
    calc
      _ = (l.a*(2*u) + l.b*(u*u)) - (l.a*(2*v) + l.b*(v*v)) := by grind
      _ = 0 := by rw [hu,hv]; omega
  exact (Int.mul_eq_zero.mp h).resolve_left (by omega)

theorem noThree (m : Int) (l : Line) (i j k : Nat) (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k)
    (hi : hit m l i = true) (hj : hit m l j = true) (hk : hit m l k = true) : False := by
  unfold hit at hi hj hk
  have h1 := slope l (i-m) (j-m) (of_decide_eq_true hi) (of_decide_eq_true hj) (by omega)
  have h2 := slope l (i-m) (k-m) (of_decide_eq_true hi) (of_decide_eq_true hk) (by omega)
  rw [Int.mul_add] at h1 h2
  have hz : l.b*(((j:Int)-m)-(k-m)) = 0 := by rw [Int.mul_sub]; omega
  have hb : l.b = 0 := (Int.mul_eq_zero.mp hz).resolve_right (by omega)
  rw [hb,Int.zero_mul,Int.zero_mul] at h1
  have h := l.proper
  omega

theorem atMostTwo (m : Int) (l : Line) (is : List Nat) (nd : is.Nodup)
    (h : ∀ i ∈ is, hit m l i = true) : is.length ≤ 2 := by
  match is with
  | [] | [_] | [_,_] => simp
  | i :: j :: k :: xs =>
    simp only [List.nodup_cons,List.mem_cons,not_or] at nd
    exact (noThree m l i j k nd.1.1 nd.1.2.1 nd.2.1.1
      (h i (by simp)) (h j (by simp)) (h k (by simp))).elim

theorem lineBound (m : Int) (ls : List Line) (is : List Nat) (nd : is.Nodup)
    (h : ∀ i ∈ is, ∃ l ∈ ls, hit m l i = true) : is.length ≤ 2*ls.length := by
  induction ls generalizing is with
  | nil =>
    cases is with
    | nil => simp
    | cons i t => simpa using h i (by simp)
  | cons l ls ih =>
    have ha := atMostTwo m l (is.filter (hit m l)) (nd.filter _) (by
      intro i hi
      exact (List.mem_filter.mp hi).2)
    have hb := ih (is.filter fun i => !(hit m l i)) (nd.filter _) (by
      intro i hi
      obtain ⟨mem,miss⟩ := List.mem_filter.mp hi
      obtain ⟨q,hq,hqi⟩ := h i mem
      rcases List.mem_cons.mp hq with he | he
      · subst q; simp [hqi] at miss
      · exact ⟨q,he,hqi⟩)
    have len := (List.filter_append_perm (hit m l) is).length_eq
    rw [List.length_append] at len
    rw [List.length_cons]
    omega

end Space
