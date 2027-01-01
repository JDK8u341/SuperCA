-- The text parser is independent of discovery. The candidate only
-- supplies a partition, a period and a source velocity.
import LinearTiles
import FleetSearch
set_option autoImplicit false
set_option maxHeartbeats 2200000
namespace SuperCA.Linear
open Space Region Region.Layer Region.Output Fleet

def readPoint (r : List String) : Option P := do
  let [x,y] := r | none
  return ⟨← x.toInt?,← y.toInt?⟩

def readGroups : Nat → List (List String) → Option (List Part)
  | 0,rows => if rows.isEmpty then some [] else none
  | n+1,rows => do
    let [dx,dy,num]::rest := rows | none
    let count ← num.toNat?
    let ps := rest.take count
    guard (0 < count && ps.length == count)
    let g : Part := ⟨⟨← dx.toInt?,← dy.toInt?⟩,← ps.mapM readPoint⟩
    return g :: (← readGroups n (rest.drop count))

def parse (s : String) : Option Model := do
  let ["SCE13",start,period,dx,dy,h,e]::rows :=
    ((s.splitOn "\n").map tokens).filter fun r => !r.isEmpty | none
  let s ← start.toNat?
  let p ← period.toNat?
  let a ← h.toNat?
  let b ← e.toNat?
  guard (s ≤ 10000000 && 0 < p && p ≤ 512 && 0 < a && 0 < b && a+b ≤ rows.length)
  let core::rest ← readGroups (a+b) rows | none
  guard (core.delta == ⟨0,0⟩)
  return ⟨s,p,⟨← dx.toInt?,← dy.toInt?⟩,core.cells,rest.take (a-1),rest.drop (a-1)⟩

def emit (xs : List P) (t : Nat) (w : Model) : List Tile :=
  if t < w.start then sparse (Blocks.simulate xs t)
  else
    let k := t-w.start
    let r := k%w.period
    render w.drift (phase r w.heads) (phase r w.emissions) (k/w.period)

theorem decomposition (w : Model) (t : Nat) (ht : w.start ≤ t) :
    w.start+(t-w.start)%w.period+(t-w.start)/w.period*w.period = t := by
  rw [Nat.add_assoc,Nat.mul_comm,Nat.add_comm ((t-w.start)%w.period),
    Nat.div_add_mod,Nat.add_sub_of_le ht]

theorem emit_ok {xs : List P} {w : Model} (v : Valid xs w) (t : Nat) :
    Covers (emit xs t w) (run (live xs) t) := by
  unfold emit
  split
  · rw [← Blocks.simCorrect]
    exact sparse_ok (Blocks.simND _ _)
  · next late =>
    have hr := Nat.mod_lt (t-w.start) v.pos
    have a := v.full _ hr ((t-w.start)/w.period)
    have b := v.size _ hr ((t-w.start)/w.period)
    rw [decomposition w t (by omega)] at a b
    rw [a] at b ⊢
    exact covers (rendering ..) b

def frame (xs : List P) (t : Nat) (w : Model) : Index.Frame :=
  if t < w.start then Index.entry (Blocks.simulate xs t)
  else
    let k := t-w.start
    let r := k%w.period
    let n := k/w.period
    let gs := phase r w.heads
    let es := phase r w.emissions
    (union (shift (scale n w.drift) (picture n gs)) (Output.board (trains w.drift es n)),
      mass gs + n*mass es)

def board (xs : List P) (t : Nat) (w : Model) := (frame xs t w).1
def population (xs : List P) (t : Nat) (w : Model) := (frame xs t w).2

theorem render_frame (xs : List P) (t : Nat) (w : Model) :
    frame xs t w = (Output.board (emit xs t w),size (emit xs t w)) := by
  unfold frame emit
  split
  · rw [Index.entry,Index.compact_correct,drawn (sparse_ok (Blocks.simND _ _)),
      ← Output.length,sparse_cells]
  · simp only [(rendering ..).len]
    congr 1
    funext x y
    simp only [render,Output.board,List.any_append,union]
    congr 1
    change shift _ (picture _ _) x y = Output.board (points _ _ _) x y
    rw [points,Bool.eq_iff_iff,lookup _ ⟨x,y⟩,sparse_cells,← live_spec,live_map,Fleet.listed_eq]

structure Sound (xs : List P) (w : Model) : Prop where
  accepted : check xs w = true
  full : ∀ t : Nat, run (live xs) t = board xs t w
  size : ∀ t : Nat, Population (run (live xs) t) (population xs t w)

theorem check_sound {xs : List P} {w : Model} (ok : check xs w = true) :
    Sound xs w := by
  have v := solution ok
  refine ⟨ok,?_,?_⟩
  · intro t
    rw [board,render_frame]
    exact (drawn (emit_ok v t)).symm
  · intro t
    rw [population,render_frame]
    exact Output.count (emit_ok v t)

def verifyFile (s cert : String) :=
  rectangle s && (parse cert).isSome && check (cells s) ((parse cert).getD default)

theorem file_sound {s cert : String} (ok : verifyFile s cert = true) :
    Sound (cells s) ((parse cert).getD default) := by
  rw [verifyFile,Bool.and_eq_true] at ok
  exact check_sound ok.2

def audit (s cert doc : String) (t : Nat) :=
  verifyFile s cert && Dump.compareDoc (emit (cells s) t ((parse cert).getD default)) doc

theorem audit_sound {s cert doc : String} {t : Nat} (ok : audit s cert doc t = true) :
    ∃ d, Dump.read doc = some d ∧ Dump.Valid d (run (live (cells s)) t) := by
  rw [audit,Bool.and_eq_true] at ok
  obtain ⟨v,h⟩ := ok
  unfold Dump.compareDoc at h
  cases e : Dump.read doc with
  | none => simp [e] at h
  | some d =>
    rw [e] at h
    exact ⟨d,rfl,Dump.checked (emit_ok (solution (file_sound v).accepted) t) h⟩

#print axioms SuperCA.Linear.file_sound
#print axioms SuperCA.Linear.audit_sound
end SuperCA.Linear
