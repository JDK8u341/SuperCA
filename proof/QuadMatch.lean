-- Compare all bits in each intersection. Neither equal population nor a
-- fingerprint is used. Extra live cells in either exterior are forbidden.
import QuadBox
set_option autoImplicit false
set_option maxHeartbeats 1800000
namespace SuperCA.Quad.Dag

variable (D E : Dag)

@[inline] def band (s : Root) (e : Box) (j : Nat) : Nat :=
  let x := (e.x-s.x).toNat
  let y := (e.y-s.y).toNat+j
  (D.tile s.key >>> (y*D.pitch+x)) &&& (2^(e.right-e.x).toNat-1)

theorem read_band {s : Root} {e : Box} {x y : Int} (term : s.terminal = true)
    (hs : (D.box s).Has x y) (h : e.Has x y) (lo : s.x ≤ e.x) (top : s.y ≤ e.y) :
    (D.band s e (y-e.y).toNat).testBit (x-e.x).toNat = D.world s x y := by
  unfold Box.Has at h
  rw [D.terminal_bits term hs]
  unfold band bits
  rw [Nat.testBit_and,Nat.testBit_two_pow_sub_one,decide_eq_true (by omega),Bool.and_true,
      Nat.testBit_shiftRight,
      show (e.y-s.y).toNat+(y-e.y).toNat = (y-s.y).toNat by omega,
      Nat.add_assoc,
      show (e.x-s.x).toNat+(x-e.x).toNat = (x-s.x).toNat by omega]

def tilesAgree (s t : Root) (e : Box) :=
  checkAll (fun j => D.band s e j == E.band t e j) (e.bottom-e.y).toNat

theorem tilesAgree_sound {s t : Root} {x y : Int}
    (a : s.terminal = true) (b : t.terminal = true)
    (u : (D.box s).Has x y) (v : (E.box t).Has x y)
    (h : D.tilesAgree E s t ((D.box s).inter (E.box t)) = true) :
    D.world s x y = E.world t x y := by
  let e := (D.box s).inter (E.box t)
  have i : e.Has x y := Box.both u v
  have j : (y-e.y).toNat < (e.bottom-e.y).toNat := by unfold Box.Has at i; omega
  have line := eq_of_beq (checkAll_iff.mp h _ j)
  have a1 := D.read_band a u i (by simp [e,Box.inter,box]; omega) (by simp [e,Box.inter,box]; omega)
  have a2 := E.read_band b v i (by simp [e,Box.inter,box]; omega) (by simp [e,Box.inter,box]; omega)
  rw [← a1,← a2,line]

-- A blank square at any depth can be handled as one leaf. The recursion
-- always splits the larger nonterminal square, and stops on disjoint spans.
def intersects : Nat → Root → Root → Bool
  | 0, s,t =>
    s.terminal && t.terminal && D.tilesAgree E s t ((D.box s).inter (E.box t))
  | n+1, s,t =>
    let e := (D.box s).inter (E.box t)
    if s.key==0 && t.key==0 || e.void then true
    else if s.terminal && t.terminal then D.tilesAgree E s t e
    else if !s.terminal && (t.terminal || decide (E.w t.d ≤ D.w s.d)) then
      four fun i j => intersects n (D.part s i j) t
    else
      four fun i j => intersects n s (E.part t i j)

theorem intersects_sound {n : Nat} {s t : Root} {x y : Int}
    (h : D.intersects E n s t = true)
    (u : (D.box s).Has x y) (v : (E.box t).Has x y) :
    D.world s x y = E.world t x y := by
  induction n generalizing s t with
  | zero =>
    simp only [intersects,Bool.and_eq_true] at h
    exact D.tilesAgree_sound E h.1.1 h.1.2 u v h.2
  | succ n ih =>
    simp only [intersects] at h
    split at h
    · next e =>
      simp only [Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq,Box.void,decide_eq_true_eq] at e
      rcases e with both|disjoint
      · rw [D.world_empty both.1,E.world_empty both.2]
      · have inside := Box.both u v
        unfold Box.Has at inside
        omega
    split at h
    · next z =>
      obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp z
      exact D.tilesAgree_sound E a b u v h
    · next no =>
      split at h
      · next z =>
        have hd : 0 < s.d := by
          simp [Root.terminal] at z
          omega
        obtain ⟨i,j,cell,eq⟩ := D.child_exists hd u
        exact eq.trans (ih (four_iff.mp h i j) cell v)
      · next z =>
        have hd : 0 < t.d := by
          by_cases g : t.d=0
          · have et : t.terminal = true := by simp [Root.terminal,g]
            simp [et] at no z
            simp [no] at z
          · omega
        obtain ⟨i,j,cell,eq⟩ := E.child_exists hd v
        exact (ih (four_iff.mp h i j) u cell).trans eq.symm

def agrees (s t : Root) :=
  D.fitsBox (E.box t) s.d s && E.fitsBox (D.box s) t.d t &&
    D.intersects E (s.d+t.d) s t

theorem agrees_sound {s t : Root} (h : D.agrees E s t = true) :
    D.world s = E.world t := by
  simp only [agrees,Bool.and_eq_true] at h
  funext x y
  by_cases a : (D.box s).Has x y
  · by_cases b : (E.box t).Has x y
    · exact D.intersects_sound E h.2 a b
    · exact (D.fitsBox_sound h.1.1 x y b).trans (E.world_out b).symm
  · exact (D.world_out a).trans (E.fitsBox_sound h.1.2 x y a).symm

#print axioms SuperCA.Quad.Dag.agrees_sound
end SuperCA.Quad.Dag
