import Sector
set_option autoImplicit false
set_option maxHeartbeats 3200000
namespace Inside
open Region Region.Layer Space

def se : P × P := (⟨58,55⟩,⟨1,1⟩)
def ne : P × P := (⟨57,9⟩,⟨1,-1⟩)
def sw : P × P := (⟨7,55⟩,⟨-1,1⟩)
def nw : P × P := (⟨6,9⟩,⟨-1,-1⟩)
def spikes := [se,ne,sw,nw]
theorem witnesses : (spikes.all fun z => ships.contains z) = true ∧
    (⟨72,36⟩ : P) ∈ bodyCells ∧ (⟨-8,36⟩ : P) ∈ bodyCells := by native_decide

theorem flank (n : Nat) :
    onCell (state n) ⟨72+2*(n:Int),36⟩ ∧ onCell (state n) ⟨-8-2*(n:Int),36⟩ := by
  constructor
  · refine (split n _).mpr (.inl ((same (n := 0) (q := ⟨72,36⟩) ?_).mpr (anchor witnesses.2.1)))
    simp [signature,grid,key,ix,iy,Chart.pad,Chart.d,sub,add,scale,det,idx,cap,move,
      Key.ext_iff,P.ext_iff] <;> repeat' first | omega | constructor | split
  · refine (split n _).mpr (.inl ((same (n := 0) (q := ⟨-8,36⟩) ?_).mpr (anchor witnesses.2.2)))
    simp [signature,grid,key,ix,iy,Chart.pad,Chart.d,sub,add,scale,det,idx,cap,move,
      Key.ext_iff,P.ext_iff] <;> repeat' first | omega | constructor | split

theorem sides (n : Nat) (p : P) (hp : onCell (state n) p) :
    -8-2*(n:Int) ≤ p.x ∧ p.x ≤ 72+2*(n:Int) := by
  have := region n p hp
  unfold Inner Corner X at this
  omega

theorem outlying (n : Nat) (p : P) (hp : onCell (state n) p) (far : 10 ≤ X p) :
    X p+Y p ≤ 44+2*(n:Int) ∨ (Corner n p ∧ X p+Y p ≤ 50+2*(n:Int)) := by
  rcases region n p hp with a|b
  · exact .inl (a.2.2 far)
  · exact .inr ⟨b,by unfold Corner at b; omega⟩

theorem tipFacts (n : Nat) (z : P × P) (hz : z ∈ spikes) :
    onCell (state n) (tip z n) ∧ 48+2*(n:Int) ≤ X (tip z n)+Y (tip z n) ∧
      23+n ≤ X (tip z n) ∧ 22+n ≤ Y (tip z n) := by
  refine ⟨(split n _).mpr (.inr ⟨z,List.contains_iff_mem.mp
    (List.all_eq_true.mp witnesses.1 z hz),rfl⟩),?_⟩
  simp only [spikes,List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl|rfl <;>
    simp only [X,Y,tip,se,ne,sw,nw,add,scale,Int.mul_neg,Int.mul_one] <;> omega

def speedBound (vs : List P) : Nat :=
  (vs.map fun v => (16*v.x).natAbs + (16*v.y).natAbs).sum

theorem speedSmall {v : P} {vs : List P} (hv : v ∈ vs) :
    -((speedBound vs : Nat) : Int) ≤ 16*v.x ∧ 16*v.x ≤ speedBound vs ∧
    -((speedBound vs : Nat) : Int) ≤ 16*v.y ∧ 16*v.y ≤ speedBound vs := by
  induction vs with
  | nil => contradiction
  | cons a as ih =>
    rw [List.mem_cons] at hv
    simp only [speedBound,List.map_cons,List.sum_cons] at *
    rcases hv with rfl|hv
    · omega
    · have := ih hv; omega

def Triple (vs : List P) (k p : Nat) :=
  ∀ q : P, onCell (state (k+4*p)) q → ∃ v ∈ vs,
    onCell (state k) (sub q (scale 16 v)) ∧
    onCell (state (k+8*p)) (add q (scale 16 v))

theorem diagonal {vs : List P} {k p : Nat} (hk : speedBound vs ≤ k) (tr : Triple vs k p)
    (z : P × P) (hz : z ∈ spikes) :
    ∃ v ∈ vs, 4*v.x = (p:Int)*z.2.x ∧ 4*v.y = (p:Int)*z.2.y := by
  let q := tip z (k+4*p)
  obtain ⟨liveQ,sum,sx,sy⟩ := tipFacts (k+4*p) z hz
  obtain ⟨v,hv,back,front⟩ := tr _ liveQ
  have slow := speedSmall hv
  let a := sub q (scale 16 v)
  let b := add q (scale 16 v)
  have far : 10 ≤ X a ∧ 10 ≤ X b := by
    change 23+_ ≤ X q at sx
    simp only [a,b,sub,add,scale,X] at sx ⊢
    omega
  have l := outlying k a back far.1
  have r := outlying (k+8*p) b front far.2
  have together : 2*(X q+Y q) ≤ X a+Y a + (X b+Y b) := by
    simp only [a,b,X,Y,sub,add,scale]
    omega
  have large : 48+2*((k+4*p:Nat):Int) ≤ X q+Y q := sum
  have both : Corner k a ∧ Corner (k+8*p) b := by
    rcases l with l|⟨l,la⟩ <;> rcases r with r|⟨r,ra⟩ <;> first | omega | exact ⟨l,r⟩
  refine ⟨v,hv,?_⟩
  clear l r together large sum sx sy
  simp only [spikes,List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl|rfl <;>
    simp only [Corner,X,Y,a,b,q,tip,se,ne,sw,nw,add,sub,scale,
      Int.mul_neg,Int.mul_one] at both ⊢ <;> omega

theorem six {vs : List P} {k p : Nat} (hk : speedBound vs ≤ k) (hp : 0 < p) (tr : Triple vs k p) :
    6 ≤ vs.length := by
  obtain ⟨a,ha,ax,ay⟩ := diagonal hk tr se (by simp [spikes])
  obtain ⟨b,hb,bx,byy⟩ := diagonal hk tr ne (by simp [spikes])
  obtain ⟨c,hc,cx,cy⟩ := diagonal hk tr sw (by simp [spikes])
  obtain ⟨d,hd,dx,dy⟩ := diagonal hk tr nw (by simp [spikes])
  obtain ⟨e,he,el,er⟩ := tr _ (flank (k+4*p)).1
  obtain ⟨f,hf,fl,fr⟩ := tr _ (flank (k+4*p)).2
  have ex := (sides _ _ el).2
  have ey := (sides _ _ er).2
  have fx := (sides _ _ fl).1
  have fy := (sides _ _ fr).1
  simp only [se,ne,sw,nw,Int.mul_one,Int.mul_neg,sub,add,scale] at ax ay bx byy cx cy dx dy ex ey fx fy
  clear el er fl fr tr hk
  have ax2 : 4*e.x = 2*(p:Int) := by omega
  have bx2 : 4*f.x = -2*(p:Int) := by omega
  clear ex ey fx fy k
  have inc : [a,b,c,d,e,f] ⊆ vs := by
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl|rfl|rfl|rfl|rfl|rfl <;> assumption
  have nd : [a,b,c,d,e,f].Nodup := by
    simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,List.nodup_nil,
      not_false_eq_true,and_true,P.ext_iff]
    repeat' first | constructor | (intro h; omega)
  exact nd.length_le_of_subset inc

theorem noChart : ¬ HasChart (live seed) := by
  intro chart
  obtain ⟨p,T,vs,hp,len,track⟩ := tracks chart 16 (by decide)
  let k := T + speedBound vs
  have tr : Triple vs k p := by
    intro q hq
    unfold state
    rw [show 56+4*(k+8*p) = 56+4*k+16*p+16*p by omega]
    unfold state at hq
    rw [show 56+4*(k+4*p) = 56+4*k+16*p by omega] at hq
    exact track (56+4*k) (by unfold k; omega) q hq
  have := six (by unfold k; omega) hp tr
  clear track tr
  omega

#print axioms Inside.noChart
end Inside
