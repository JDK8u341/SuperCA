import Survey
set_option autoImplicit false
open SuperCA Region

def row (line : String) : Option (String × Bool) := do
  let w::h::label::base::period::pop::bit::grid := tokens line | none
  let d : Extent := ⟨← w.toNat?,← h.toNat?⟩
  let model : Fleet.Model := ⟨← base.toNat?,← period.toNat?⟩
  let m ← pop.toNat?
  let b ← bit.toNat?
  let source := String.intercalate "\n" grid
  guard (d.matches source)
  let q := P.mk (d.width/2:Nat) (d.height/2:Nat)
  return (s!"{w}x{h},{label}",Survey.verify (cells source) model (2^64-1) m q b)

def main (args : List String) : IO UInt32 := do
  let [input,output] := args | do
    IO.eprintln "expected input and output filenames"
    return 2
  let file ← IO.FS.Handle.mk input .read
  let log ← IO.FS.Handle.mk output .write
  let mut n := 0
  let mut errors := 0
  repeat
    let line ← file.getLine
    if line.isEmpty then break
    let some (id,ok) := row line | do
      IO.eprintln s!"invalid input on line {n+1}"
      return 2
    log.putStrLn s!"{id},{ok}"
    if !ok then errors := errors + 1
    n := n+1
    if n%32 == 0 || !ok then log.flush
  log.flush
  IO.println s!"checked {n} records, {errors} errors"
  return if errors == 0 && n > 0 then 0 else 1
