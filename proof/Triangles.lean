-- Exact, duplicate-free enumeration of affine point, segment and triangle domains.
set_option autoImplicit false
set_option maxHeartbeats 800000
namespace Region

theorem mapND {α β : Type} (f : α → β) {xs : List α} (h : xs.Nodup)
    (inj : ∀ a b, f a = f b → a = b) : (xs.map f).Nodup := by
  induction xs with
  | nil => exact .nil
  | cons x xs ih =>
    rw [List.nodup_cons] at h
    rw [List.map_cons,List.nodup_cons]
    refine ⟨?_,ih h.2⟩
    intro q
    obtain ⟨y,hy,e⟩ := List.mem_map.mp q
    exact h.1 (inj y x e ▸ hy)

theorem flatND {α β : Type} (f : α → List β) {xs : List α} (h : xs.Nodup)
    (each : ∀ a ∈ xs, (f a).Nodup)
    (unique : ∀ a ∈ xs, ∀ b ∈ xs, ∀ z ∈ f a, z ∈ f b → a = b) :
    (xs.flatMap f).Nodup := by
  induction xs with
  | nil => exact .nil
  | cons x xs ih =>
    rw [List.nodup_cons] at h
    rw [List.flatMap_cons,List.nodup_append]
    refine ⟨each x (by simp),ih h.2 (fun a ha => each a (by simp [ha]))
        (fun a ha b hb => unique a (by simp [ha]) b (by simp [hb])),?_⟩
    intro z hz w hw e
    subst w
    obtain ⟨b,hb,hzb⟩ := List.mem_flatMap.mp hw
    exact h.1 (unique x (by simp) b (by simp [hb]) z hz hzb ▸ hb)

-- Strict inclusion in a finite list forces strict inequality of sizes.
theorem sameSet {α : Type} {xs ys : List α} (h : xs.Nodup)
    (sub : xs ⊆ ys) (le : ys.length ≤ xs.length) (z : α) : z ∈ xs ↔ z ∈ ys := by
  refine ⟨fun e => sub e,fun e => ?_⟩
  by_cases hz : z ∈ xs
  · exact hz
  have nd := List.nodup_cons.mpr ⟨hz,h⟩
  have len := nd.length_le_of_subset (show z :: xs ⊆ ys by
    intro a ha
    rcases List.mem_cons.mp ha with rfl | ha
    · exact e
    · exact sub ha)
  simp at len
  omega

abbrev AB := Nat × Nat

def row (m : Nat) : List AB := (List.range (m+1)).map fun j => (0,j)
def inc (p : AB) : AB := (p.1+1,p.2)
def tri : Nat → List AB
  | 0 => [(0,0)]
  | m+1 => row (m+1) ++ (tri m).map inc

theorem mem_row (a b m : Nat) : (a,b) ∈ row m ↔ a = 0 ∧ b ≤ m := by
  simp [row]
  omega

theorem mem_tri (a b m : Nat) : (a,b) ∈ tri m ↔ a+b ≤ m := by
  induction m generalizing a with
  | zero => simp [tri]
  | succ m ih =>
    rw [tri,List.mem_append,mem_row,List.mem_map]
    constructor
    · rintro (h|⟨⟨x,y⟩,h,e⟩)
      · omega
      · simp only [inc,Prod.mk.injEq] at e
        have := (ih x).mp (e.2 ▸ h)
        omega
    · intro h
      cases a with
      | zero => left; omega
      | succ a => exact .inr ⟨(a,b),(ih a).mpr (by omega),rfl⟩

theorem rowND (m : Nat) : (row m).Nodup := by
  exact mapND _ List.nodup_range (by simp)

theorem triND (m : Nat) : (tri m).Nodup := by
  induction m with
  | zero => simp [tri]
  | succ m ih =>
    rw [tri,List.nodup_append]
    refine ⟨rowND _,mapND _ ih (by simp [inc]),?_⟩
    rintro ⟨x,y⟩ h b hb rfl
    obtain ⟨⟨s,t⟩,_,eq⟩ := List.mem_map.mp hb
    have := (mem_row _ _ _).mp h
    simp [inc] at eq
    omega

theorem triLen (m : Nat) : 2 * (tri m).length = (m+1)*(m+2) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    simp only [tri,row,List.length_append,List.length_map,List.length_range]
    grind

-- fx/fy indicate free coordinates. edge requires equality instead of ≤.
def coords (fx fy edge : Bool) (m : Nat) : List AB :=
  if fx then
    if fy then
      if edge then (List.range (m+1)).map fun i => (i,m-i)
      else tri m
    else
      if edge then [(m,0)]
      else (List.range (m+1)).map fun i => (i,0)
  else
    if fy then
      if edge then [(0,m)]
      else row m
    else if edge then [] else [(0,0)]

theorem mem_coords (fx fy edge : Bool) (m a b : Nat) (hm : 0 < m) :
    (a,b) ∈ coords fx fy edge m ↔
      (fx = true ∨ a = 0) ∧ (fy = true ∨ b = 0) ∧
      (if edge then a+b = m else a+b ≤ m) := by
  cases fx <;> cases fy <;> cases edge <;>
    simp [coords,mem_row,mem_tri] <;> try omega
  all_goals
    constructor
    · rintro ⟨z,h,e,w⟩; omega
    · intro h; exact ⟨a,by omega,by omega,by omega⟩

theorem coordsND (fx fy edge : Bool) (m : Nat) : (coords fx fy edge m).Nodup := by
  cases fx <;> cases fy <;> cases edge <;> simp [coords,rowND,triND]
  all_goals exact mapND _ List.nodup_range (by simp)

def pointCount (fx fy edge : Bool) (m : Nat) : Nat :=
  if fx && fy then (if edge then m+1 else (m+1)*(m+2)/2)
  else if fx || fy then (if edge then 1 else m+1)
  else if edge then 0 else 1

theorem coordsLen (fx fy edge : Bool) (m : Nat) :
    (coords fx fy edge m).length = pointCount fx fy edge m := by
  have h := triLen m
  cases fx <;> cases fy <;> cases edge <;>
    simp [coords,pointCount,row]
  omega

end Region
