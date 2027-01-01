import Outside
set_option autoImplicit false
set_option maxHeartbeats 2600000
open Space Region Region.Layer
namespace FourMovers

def Triple (dirs : List P) (k p : Nat) :=
  ∀ q : P, onCell (early (k+p)) q →
    ∃ v ∈ dirs, onCell (early k) (sub q (scale 4 v)) ∧
      onCell (early (k+p+p)) (add q (scale 4 v))

theorem diag {dirs : List P} {k p : Nat} (hk : 4 ≤ k) (ht : Triple dirs k p)
    (z : P × P) (hz : z ∈ corners) :
    ∃ v ∈ dirs, 4*v.x = (p:Int)*z.2.x ∧ 4*v.y = (p:Int)*z.2.y := by
  obtain ⟨v,hv,back,fwd⟩ := ht _ (spike z hz (k+p) (by omega)).1
  obtain ⟨lo,hit⟩ := (spike z hz k hk).2 _ back
  have hi := ((spike z hz (k+p+p) (by omega)).2 _ fwd).1
  have eq : sub (tip z (k+p)) (scale 4 v) = tip z k := by
    apply hit
    have mirror : proj z.2 (sub (tip z (k+p)) (scale 4 v)) +
          proj z.2 (add (tip z (k+p)) (scale 4 v)) =
          proj z.2 (tip z k) + proj z.2 (tip z (k+p+p)) := by
      simp only [proj,sub,add,tip,scale,Int.natCast_add]
      grind
    omega
  refine ⟨v,hv,?_⟩
  simp only [P.ext_iff,sub,add,tip,scale,Int.natCast_add] at eq
  constructor <;> grind

theorem twoMore {dirs : List P} {k p : Nat} (hk : 4 ≤ k) (ht : Triple dirs k p) :
    (∃ v ∈ dirs, 4*v.x = 2*(p:Int)) ∧ (∃ v ∈ dirs, 4*v.x = -2*(p:Int)) := by
  constructor
  · obtain ⟨v,hv,back,fwd⟩ := ht _ (sideCell east (.inl rfl) (k+p))
    have lo := (sides k hk _ back).2
    have hi := (sides (k+p+p) (by omega) _ fwd).2
    simp only [sub,add,tip,scale,east] at lo hi
    exact ⟨v,hv,by omega⟩
  · obtain ⟨v,hv,back,fwd⟩ := ht _ (sideCell west (.inr rfl) (k+p))
    have lo := (sides k hk _ back).1
    have hi := (sides (k+p+p) (by omega) _ fwd).1
    simp only [sub,add,tip,scale,west] at lo hi
    exact ⟨v,hv,by omega⟩

theorem six {dirs : List P} {k p : Nat} (hk : 4 ≤ k) (hp : 0 < p) (ht : Triple dirs k p) :
    6 ≤ dirs.length := by
  obtain ⟨a,ha,ax,ay⟩ := diag hk ht ru (by simp [corners])
  obtain ⟨b,hb,bx,byy⟩ := diag hk ht rd (by simp [corners])
  obtain ⟨c,hc,cx,cy⟩ := diag hk ht lu (by simp [corners])
  obtain ⟨d,hd,dx,dy⟩ := diag hk ht ld (by simp [corners])
  obtain ⟨⟨e,he,ex⟩,⟨f,hf,fx⟩⟩ := twoMore hk ht
  simp only [ru,rd,lu,ld,Int.mul_one,Int.mul_neg] at ax ay bx byy cx cy dx dy
  have sub : [a,b,c,d,e,f] ⊆ dirs := by
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl|rfl|rfl|rfl|rfl|rfl <;> assumption
  have nd : [a,b,c,d,e,f].Nodup := by
    simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,List.nodup_nil,
      not_false_eq_true,and_true,P.ext_iff]
    omega
  exact nd.length_le_of_subset sub

-- No restriction on the prefix, period, origin, caps, axes, or lookup
-- tables. This rules out *the entire one-chart language* for this seed.
theorem noChart : ¬ HasChart b := by
  intro h
  obtain ⟨p,T,dirs,pos,len,track⟩ := tracks h 4 (by decide)
  let k := T+4
  have ht : Triple dirs k p := by
    intro q hq
    unfold early time at hq ⊢
    rw [show 56+4*(k+p) = 56+4*k + 4*p by omega] at hq
    rw [show 56+4*(k+p+p) = 56+4*k + 4*p + 4*p by omega]
    exact track (56+4*k) (by unfold k; omega) q hq
  have sixOrMore := six (by unfold k; omega) pos ht
  omega

theorem rejectedEverySCR (w' : Spec) : Region.verify seed w' ≠ true := by
  intro h
  have l := Region.verified h
  exact noChart ⟨w'.c,w'.period,w'.start,dictionary (ph seed w'),l.chart,l.positive,
    all_future l⟩

theorem strictExtension : (¬ HasChart b) ∧ SuperCA.Sound seed model :=
  ⟨noChart,valid⟩

#print axioms FourMovers.noChart
#print axioms FourMovers.rejectedEverySCR
#print axioms FourMovers.strictExtension
end FourMovers
