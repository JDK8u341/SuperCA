import RunIndex
set_option autoImplicit false
open SuperCA SuperCA.RunIndex Region

-- A small command-line frontend. The Readers are covered by
-- accept_sound, guess_sound and Points.sound. File I/O and formatting are outside Lean's
-- mathematical statement. Times are arbitrary Nat values, coordinates Int.
def answer (read : Reader) (line : String) : IO Unit := do
  match tokens line with
  | [] => pure ()
  | [s] =>
    let some t := s.toNat? | throw (IO.userError "expected natural time")
    IO.println (read t).2
  | [s,u,v] =>
    let some t := s.toNat? | throw (IO.userError "expected natural time")
    let some x := u.toInt? | throw (IO.userError "expected integer x")
    let some y := v.toInt? | throw (IO.userError "expected integer y")
    IO.println ((read t).1 x y).toNat
  | [s,u,v,a,b] =>
    let some t := s.toNat? | throw (IO.userError "expected natural time")
    let some x := u.toInt? | throw (IO.userError "expected integer x")
    let some y := v.toInt? | throw (IO.userError "expected integer y")
    let some w := a.toNat? | throw (IO.userError "expected natural width")
    let some h := b.toNat? | throw (IO.userError "expected natural height")
    if w == 0 || h == 0 || w > 65536 || h > 65536 || w*h > 67108864 then
      throw (IO.userError "invalid window size")
    let frame := read t
    for row in window frame.1 x y w h do
      IO.println (String.ofList (row.map (fun live => if live then 'O' else '.')))
  | _ => throw (IO.userError "expected T, T X Y, or T X Y W H")

def runQuery (extent : Option Extent) (args : List String) : IO UInt32 := do
  let mode::file::param::rest := args | do
    IO.eprintln "Query.lean auto FILE HORIZON [T [X Y [W H]]]"
    IO.eprintln "Query.lean points FILE HORIZON [T [X Y [W H]]]"
    IO.eprintln "Query.lean replay FILE CERTIFICATE [T [X Y [W H]]]"
    IO.eprintln "Query.lean dump FILE CERTIFICATE T"
    IO.eprintln "Query.lean audit FILE CERTIFICATE T DUMP"
    return 2
  let s ← IO.FS.readFile file
  let coords := if mode == "points" then Points.parse s else some []
  let some initial := coords | do
    IO.eprintln "expected two decimal integers per nonempty line"
    return 2
  if let some d := extent then
    let valid := if mode == "points" then Points.fits d initial else d.matches s
    unless valid do
      IO.eprintln s!"expected a valid initial rectangle of size {d.width}x{d.height}"
      return 2
  if mode == "dump" then
    let [ts] := rest | throw (IO.userError "dump requires T")
    let some t := ts.toNat? | throw (IO.userError "expected natural time")
    let c ← IO.FS.readFile param
    if c.startsWith "SCX11" then
      unless Meeting.verifyFile s c do
        IO.eprintln "UNKNOWN"
        return 3
      Dump.print (Meeting.emit (cells s) t ((Meeting.parse c).getD default))
      return 0
    if c.startsWith "SCV12" then
      unless Fleet.verifyFile s c do
        IO.eprintln "UNKNOWN"
        return 3
      Dump.print (Fleet.emit (cells s) t ((Fleet.parse c).getD default))
      return 0
    if c.startsWith "SCE13" then
      unless Linear.verifyFile s c do
        IO.eprintln "UNKNOWN"
        return 3
      Dump.print (Linear.emit (cells s) t ((Linear.parse c).getD default))
      return 0
    if c.startsWith "SCG1" then
      let some m := Geometric.accept s c | do
        IO.eprintln "UNKNOWN"
        return 3
      Dump.print (Geometric.emit (cells s) t m)
      return 0
    if c.startsWith "SCU14" then
      let some m := Mix.accept s c | do
        IO.eprintln "UNKNOWN"
        return 3
      Dump.print (Mix.emit (cells s) t m)
      return 0
    unless fastFile s c do
      IO.eprintln "UNKNOWN"
      return 3
    Dump.print (Export.emit (cells s) t ((parse c).getD default))
    return 0
  if mode == "audit" then
    let [ts,name] := rest | throw (IO.userError "audit requires T DUMP")
    let some t := ts.toNat? | throw (IO.userError "expected natural time")
    let c ← IO.FS.readFile param
    let doc ← IO.FS.readFile name
    let checked := if c.startsWith "SCX11" then Meeting.audit s c doc t
      else if c.startsWith "SCV12" then Fleet.audit s c doc t
      else if c.startsWith "SCE13" then Linear.audit s c doc t
      else if c.startsWith "SCG1" then Geometric.audit s c doc t
      else if c.startsWith "SCU14" then Mix.audit s c doc t
      else Dump.audit s c doc t
    if checked then
      IO.println "VERIFIED"
      return 0
    IO.eprintln "REJECTED"
    return 1
  let result ← match mode with
    | "auto" => do
      let some n := param.toNat? | throw (IO.userError "expected a nonnegative horizon")
      pure (guess s n)
    | "points" => do
      let some n := param.toNat? | throw (IO.userError "expected a nonnegative horizon")
      pure (Points.solve initial n)
    | "replay" => do
      let c ← IO.FS.readFile param
      pure (accept s c 255)
    | _ => throw (IO.userError "mode must be auto, points, replay, dump or audit")
  let some read := result | do
    IO.eprintln "UNKNOWN"
    return 3
  if rest.isEmpty then
    let stdin ← IO.getStdin
    repeat
      let line ← stdin.getLine
      if line.isEmpty then break
      answer read line
  else answer read (String.intercalate " " rest)
  return 0

def main (args : List String) : IO UInt32 := do
  match args with
  | "--size"::raw::more =>
    let some d := readSize raw | do
      IO.eprintln "expected --size WIDTHxHEIGHT or --size N, each side 1..4096"
      return 2
    runQuery (some d) more
  | _ => runQuery none args
