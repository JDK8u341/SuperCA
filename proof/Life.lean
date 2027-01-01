-- Conway's B3/S23 on the infinite integer plane, shared by both proofs.
set_option autoImplicit false
namespace Space

abbrev Board := Int → Int → Bool

def nextBit (c nw n ne w e sw s se : Bool) : Bool :=
  let k := nw.toNat + n.toNat + ne.toNat + w.toNat + e.toNat +
           sw.toNat + s.toNat + se.toNat
  k == 3 || (c && k == 2)

def step (b : Board) : Board := fun x y =>
  nextBit (b x y)
    (b (x-1) (y-1)) (b x (y-1)) (b (x+1) (y-1))
    (b (x-1) y)                 (b (x+1) y)
    (b (x-1) (y+1)) (b x (y+1)) (b (x+1) (y+1))

def run (b : Board) : Nat → Board
  | 0 => b
  | t+1 => step (run b t)

end Space
