-- SCQ1 reader. All offsets are little-endian byte offsets. Heights and
-- sizes are checked before constructing the (lazy) transition tables.
import QuadTrace
set_option autoImplicit false
namespace SuperCA.Quad
open Space

namespace Binary

@[inline] def byte (s : ByteArray) (i : Nat) : Nat :=
  if h : i<s.size then s[i].toNat else 0
@[inline] def word (s : ByteArray) (i : Nat) : Nat :=
  byte s i + 256 * (byte s (i+1) + 256 * (byte s (i+2) + 256 * byte s (i+3)))
@[inline] def wide (s : ByteArray) (i : Nat) : Nat :=
  word s i + 4294967296 * word s (i+4)
def coord (s : ByteArray) (i : Nat) : Int :=
  let z := wide s i
  if z < 2^63 then z else (z:Int)-2^64
@[inline] def quad (s : ByteArray) (i : Nat) : Q Nat :=
  ⟨word s i,word s (i+4),word s (i+8),word s (i+12)⟩
def root (s : ByteArray) (i : Nat) : Root :=
  ⟨word s i,word s (i+4),coord s (i+8),coord s (i+16)⟩

structure Layer where
  children : Nat
  nodes : Nat
  facts : Nat
  start : Nat
  moves : Nat
  stride : Nat
  deriving Inhabited, Repr

@[inline] def getLayer (ls : Array Layer) (d : Nat) :=
  if h : d<ls.size then ls[d] else default

@[inline] def pos (ls : Array Layer) (d i : Nat) :=
  let a := getLayer ls d
  a.moves+i*a.stride

@[inline] def readMove (s : ByteArray) (i : Nat) : Move :=
  let hi := word s (i+12)
  ⟨word s i,word s (i+4),word s (i+8) + 4294967296 * (hi%2147483648),
    decide (2147483648 ≤ hi)⟩

def tables (s : ByteArray) (b q : Nat) (leaves : Array Nat) (ls : Array Layer) : Dag where
  side := b
  quantum := q
  base := fun i => if h : i<leaves.size then leaves[i] else 0
  row := fun d i => quad s ((getLayer ls d).start+16*(i-1))
  size := fun d => (getLayer ls d).facts
  claim := fun d i => readMove s (pos ls d i)
  first := fun d ix i j k l =>
    word s (pos ls d ix+16+4*(i.toNat+k.toNat+3*(j.toNat+l.toNat)))
  second := fun d ix i j => word s (pos ls d ix+52+4*(i.toNat+2*j.toNat))

def validLayer (s : ByteArray) (l : Layer) : Bool :=
  Dag.checkAll (fun i =>
    (quad s (l.start+16*i)).every fun k => decide (k ≤ l.children)) l.nodes &&
  Dag.checkAll (fun i =>
    let p := l.moves+i*l.stride
    let m := readMove s p
    decide (m.src ≤ l.nodes ∧ m.dst ≤ l.children) &&
      (l.stride==16 || (m.src != 0 && m.time != 0) ||
        Dag.checkAll (fun j => word s (p+16+4*j)==0) 13)) l.facts

def ops (s : ByteArray) (start n : Nat) : Option (List Op) := do
  let mut acc := []
  for i in [:n] do
    let p := start+24*i
    let refs := quad s (p+8)
    let dst := word s (p+4)
    match word s p with
    | 0 =>
      guard (same refs ⟨0,0,0,0⟩)
      acc := Op.shrink dst :: acc
    | 1 => acc := Op.jump dst refs :: acc
    | _ => return ← none
  return acc.reverse

def readLeaves (s : ByteArray) (start n b bytes : Nat) : Option (Array Nat) := do
  let bound := 2^b
  let mut leaves := #[0]
  let mut p := start
  for _ in [:n] do
    let mut z := 0
    for i in [:b] do
      let a := if bytes=8 then wide s p else wide s p + (wide s (p+8) <<< 64)
      guard (a<bound)
      z := z ||| (a <<< (i*(b+b)))
      p := p+bytes
    leaves := leaves.push z
  return leaves

end Binary
open Binary

structure Certificate where
  dag : Dag
  height : Nat
  route : Route

def parse (s : ByteArray) : Option Certificate := do
  guard (s.size≥80 && word s 0==0x31514353)
  let b := word s 4
  let q := word s 8
  let h := word s 12
  guard (2 ≤ b && b ≤ 128 && 0 < q && q+q ≤ b && 1 ≤ h && h ≤ 63)
  let r := root s 16
  let v := root s 40
  guard (1 ≤ r.d && r.d ≤ h && 1 ≤ v.d && v.d ≤ h)
  let a := word s 64
  let n := word s 68
  let c := word s 72
  let l := word s 76
  let start := 80+8*h
  let dataPos := start+24*(a+n+c)
  let bytes := 8*((b+63)/64)
  let mut p := dataPos+bytes*b*l
  guard (p ≤ s.size)
  let mut ls := #[]
  let mut prev := l
  for d in [:h] do
    let m := word s (80+8*d)
    let f := word s (84+8*d)
    let stride := if d=0 then 16 else 68
    let info : Layer := ⟨prev,m,f,p,p+16*m,stride⟩
    ls := ls.push info
    prev := m
    p := info.moves + stride*f
  guard (p=s.size)
  guard (r.key ≤ (getLayer ls (r.d-1)).nodes && v.key ≤ (getLayer ls (v.d-1)).nodes)
  let before ← ops s start a
  let loop ← ops s (start+24*a) n
  let after ← ops s (start+24*(a+n)) c
  let leaves ← readLeaves s dataPos l b bytes
  guard (ls.all (validLayer s))
  return ⟨tables s b q leaves ls,h,⟨r,before,loop,after,v⟩⟩

def Certificate.start (c : Certificate) := c.dag.world c.route.initial
def Certificate.finish (c : Certificate) := c.dag.world c.route.final
def Certificate.check (c : Certificate) (t : Nat) :=
  c.dag.accept c.height c.route t

theorem Certificate.sound {c : Certificate} {t : Nat} (ok : c.check t = true) :
    run c.start t = c.finish :=
  c.dag.accept_sound ok

#print axioms SuperCA.Quad.Certificate.sound
end SuperCA.Quad
