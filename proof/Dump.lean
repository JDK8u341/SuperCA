-- Exact (order-insensitive) cross-check of the compressed text written
-- by any implementation. Equality of headers or total size alone is
-- insufficient. Every affine term must match the proved encoding.
import Export
set_option autoImplicit false
set_option maxHeartbeats 1900000
namespace SuperCA.Dump
open Space Region Region.Output

structure File where
  pop : Nat
  terms : List Tile
  deriving Inhabited, Repr

def record (row : List String) : Option Tile := do
  let ["TILE",d,x,y,ax,ay,bx,byy,k] := row | none
  let p : P := ⟨← x.toInt?,← y.toInt?⟩
  let a : P := ⟨← ax.toInt?,← ay.toInt?⟩
  let b : P := ⟨← bx.toInt?,← byy.toInt?⟩
  let n ← k.toNat?
  match d with
  | "0" => do guard (n == 0); return .point p
  | "1" => return .line p a n
  | "2" => return .triangle p a b n
  | _ => none

def basic (origin stride : P) (copies : Nat) (row : List String) : Option Tile := do
  let [x,y] := row | none
  let q := add origin ⟨← x.toInt?,← y.toInt?⟩
  if stride == ⟨0,0⟩ then return .point q
  return .line q stride (copies-1)

-- A repeated version-1 block becomes one line per relative cell.
-- The repetition count is unbounded and never used as an iteration limit.
def blocks : Nat → List (List String) → Option (List Tile)
  | 0,rows => if rows.isEmpty then some [] else none
  | k+1,rows => do
    let ["BLOCK",x,y,n,dx,dy,sz]::rest := rows | none
    let offset : P := ⟨← x.toInt?,← y.toInt?⟩
    let stride : P := ⟨← dx.toInt?,← dy.toInt?⟩
    let count ← n.toNat?
    guard (0 < count && (count == 1 || stride != ⟨0,0⟩))
    let m ← sz.toNat?
    let group := rest.take m
    guard (m > 0 && group.length == m)
    let points ← group.mapM (basic offset stride count)
    return points ++ (← blocks k (rest.drop m))

def read (doc : String) : Option File := do
  let head::rows := ((doc.splitOn "\n").map tokens).filter (fun r => !r.isEmpty) | none
  let ["LIFE64",v,k,n] := head | none
  let num ← k.toNat?
  let pop ← n.toNat?
  if v == "1" then
    guard (num ≤ rows.length)
    let points ← blocks num rows
    guard (size points == pop)
    return ⟨pop,points⟩
  guard (v == "2" && num == rows.length)
  return ⟨pop,← rows.mapM record⟩

def tuple : Tile → Nat × Int × Int × Int × Int × Int × Int × Nat
  | .point p => (0,p.x,p.y,0,0,0,0,0)
  | .line p a n => (1,p.x,p.y,a.x,a.y,0,0,n)
  | .triangle p a b n => (2,p.x,p.y,a.x,a.y,b.x,b.y,n)

def before (a b : Tile) : Bool :=
  let (d,x,y,u,v,g,h,n) := tuple a
  let (e,i,j,r,s,t,z,m) := tuple b
  if x != i then x < i else if y != j then y < j else
  if d != e then d < e else if u != r then u < r else if v != s then v < s else
  if g != t then g < t else if h != z then h < z else n ≤ m
def checks (tiles : List Tile) (d : File) :=
  (size tiles == d.pop) && (tiles.mergeSort before == d.terms.mergeSort before)

def Valid (d : File) (b : Board) :=
  Covers d.terms b ∧ Output.board d.terms = b ∧ Population b d.pop

theorem checked {ts : List Tile} {d : File} {b : Board}
    (ok : Covers ts b) (h : checks ts d = true) : Valid d b := by
  simp only [checks,Bool.and_eq_true,beq_iff_eq] at h
  have p : ts.Perm d.terms :=
    (List.mergeSort_perm ts before).symm.trans (h.2.symm ▸ List.mergeSort_perm d.terms before)
  have e := Output.perm p ok
  exact ⟨e,drawn e,h.1 ▸ Output.count ok⟩

def compareDoc (ts : List Tile) (doc : String) : Bool := (read doc).any (checks ts)

def audit (s cert doc : String) (t : Nat) : Bool :=
  fastFile s cert && compareDoc (Export.emit (cells s) t ((parse cert).getD default)) doc

theorem compared {xs : List P} {w : Program} (v : Sound xs w)
    {t : Nat} {doc : String} (h : compareDoc (Export.emit xs t w) doc = true) :
    ∃ d, read doc = some d ∧ Valid d (run (live xs) t) := by
  unfold compareDoc at h
  cases e : read doc with
  | none => simp [e] at h
  | some d =>
    rw [e] at h
    exact ⟨d,rfl,checked (Export.emit_ok v t) h⟩

theorem audit_sound {s cert doc : String} {t : Nat} (h : audit s cert doc t = true) :
    ∃ d, read doc = some d ∧ Valid d (run (live (cells s)) t) := by
  rw [audit,Bool.and_eq_true] at h
  exact compared (file_sound (fast_file h.1)) h.2

def line (t : Tile) : String :=
  let (d,x,y,a,b,c,e,n) := tuple t
  s!"TILE {d} {x} {y} {a} {b} {c} {e} {n}"

def print (ts : List Tile) : IO Unit := do
  IO.println s!"LIFE64 2 {ts.length} {size ts}"
  for t in ts do IO.println (line t)

#print axioms SuperCA.Dump.audit_sound
end SuperCA.Dump
