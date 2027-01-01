import BendPatch
set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace Region.Bend
open Space

def straight (w : Warp) (xs : List P) := xs.map (turn w)

theorem straightND {w : Warp} (hw : w.unit = true) {xs : List P} (nd : xs.Nodup) :
    (straight w xs).Nodup := by
  apply mapND _ nd
  intro a b h
  have e := congrArg (undo w) h
  rwa [undo_turn hw,undo_turn hw] at e

theorem straightCell {w : Warp} (hw : w.unit = true) (xs : List P) (p : P) :
    live (straight w xs) p.x p.y = live xs (undo w p).x (undo w p).y := by
  rw [Bool.eq_iff_iff,live_spec _ p,live_spec _ (undo w p),straight,List.mem_map]
  constructor
  · rintro ⟨a,h,rfl⟩
    rwa [undo_turn hw]
  · exact fun h => ⟨_,h,turn_undo hw p⟩

def invert (w : Warp) (b : Board) : Board := fun x y =>
  let q := turn w ⟨x,y⟩
  b q.x q.y

theorem invert_count {w : Warp} (hw : w.unit = true) {b : Board} {n : Nat} (h : Population b n) :
    Population (invert w b) n := by
  obtain ⟨xs,nd,len,liveB⟩ := h
  have inj (p q : P) (e : undo w p = undo w q) : p = q := by
    have a := congrArg (turn w) e
    rwa [turn_undo hw,turn_undo hw] at a
  refine ⟨xs.map (undo w),mapND _ nd inj,by rwa [List.length_map],?_⟩
  intro p
  rw [invert,liveB (turn w p),List.mem_map]
  constructor
  · exact fun hp => ⟨_,hp,undo_turn hw _⟩
  · rintro ⟨q,hq,rfl⟩
    rwa [turn_undo hw]

def decode (m : Scheme) (xs : List P) (n : Nat) : Board := fun x y =>
  let b := refPoint m n ⟨x,y⟩
  live xs b.x b.y

def total (m : Scheme) (xs : List P) := Band.total m.flat (straight m.warp xs)

theorem undo_decode {m : Scheme} (hm : m.ok = true) (xs : List P) (n : Nat) :
    invert m.warp (Band.decode m.flat (straight m.warp xs) n) = decode m xs n := by
  rw [Scheme.ok,Bool.and_eq_true,Bool.and_eq_true] at hm
  funext x y
  exact straightCell hm.1.1 xs (Band.basePoint m.flat n (turn m.warp ⟨x,y⟩))

theorem counts {m : Scheme} (hm : m.ok = true) {xs : List P} (nd : xs.Nodup) (n : Nat) :
    Population (decode m xs n) ((total m xs).eval n) := by
  have hw := hm
  rw [Scheme.ok,Bool.and_eq_true,Bool.and_eq_true] at hw
  rw [← undo_decode hm]
  exact invert_count hw.1.1 (Band.counts (flat_ok hm) (straightND hw.1.1 nd) n)

def subsetTest (m : Scheme) (n : Nat) (xs target : List P) : Bool :=
  Band.subsetTest m.flat n (straight m.warp xs) (straight m.warp target)

theorem subset_sound {m : Scheme} (hm : m.ok = true) {n : Nat} {xs target : List P}
    (nd : xs.Nodup) (len : (total m target).eval n = xs.length)
    (test : subsetTest m n xs target = true) :
    live xs = decode m target n := by
  have hw := hm
  rw [Scheme.ok,Bool.and_eq_true,Bool.and_eq_true] at hw
  rw [← undo_decode hm]
  have h := Band.subset_sound (flat_ok hm) (straightND hw.1.1 nd)
    (by simpa only [total,straight,List.length_map] using len) test
  rw [← h]
  funext x y
  rw [invert,straightCell hw.1.1 _ (turn m.warp ⟨x,y⟩),undo_turn hw.1.1]

#print axioms Region.Bend.counts
#print axioms Region.Bend.subset_sound
end Region.Bend
