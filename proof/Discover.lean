import SearchCache
set_option autoImplicit false
set_option maxHeartbeats 1600000
namespace SuperCA.Discover
open Region Space Std

-- A second, executable searcher, written entirely in Lean. The fast C++
-- heuristic is independent. Neither searcher is in the trust boundary.
def candidates (h : Snapshots) : List Nat :=
  let endTime := h.size
  let sizes := h.map (fun xs => (xs.length : Int))
  ((List.range (endTime/4)).map Nat.succ).filter fun p =>
    (List.range p).all fun k =>
      let i := endTime-1-k
      let val := fun j => sizes.getD j 0
      let d := val i - 2*val (i-p) + val (i-2*p)
      d > 0 && d == val (i-p) - 2*val (i-2*p) + val (i-3*p)

def dirs (r : Nat) := (List.range (2*r+1)).flatMap fun (i : Nat) =>
  (List.range (2*r+1)).filterMap fun (j : Nat) =>
    let x := (i:Int)-r
    let y := (j:Int)-r
    if Nat.gcd x.natAbs y.natAbs = 1 then some (P.mk x y) else none

def greater (h a b : P) :=
  let u := Layer.proj h a
  let v := Layer.proj h b
  u > v || (u == v && (a.x > b.x || (a.x == b.x && a.y ≥ b.y)))

def extreme (d : P) (xs : Picture) :=
  xs.foldl (fun a b => if greater d a b then a else b) (xs.head?.getD default)

def inside (a : P) (p : Nat) := a.x.natAbs ≤ p && a.y.natAbs ≤ p
def speeds (a b : Picture) (p : Nat) :=
  (((dirs 2).map (fun d => sub (extreme d b) (extreme d a))).filter
    (fun q => inside q p)).eraseDups

def centre (xs : Picture) : P :=
  let maxX := (extreme ⟨1,0⟩ xs).x
  let minX := (extreme ⟨-1,0⟩ xs).x
  let maxY := (extreme ⟨0,1⟩ xs).y
  let minY := (extreme ⟨0,-1⟩ xs).y
  ⟨(maxX+minX)/2,(maxY+minY)/2⟩

def fitBases (vs : List P) (origin : P) (elapsed : Nat) : List Chart :=
  if vs.length < 3 || vs.length > 10 then [] else
  let mids := vs.flatMap fun a => vs.filterMap fun b =>
    let c := add a b
    if c.x%2 == 0 && c.y%2 == 0 then some (P.mk (c.x/2) (c.y/2)) else none
  (⟨0,0⟩::vs++mids).eraseDups.flatMap fun drift =>
    let axes := (vs.filterMap fun v =>
      let q := sub v drift
      if q = ⟨0,0⟩ then none else
      some (if q.x < 0 || (q.x == 0 && q.y < 0) then scale (-1) q else q)).eraseDups
    axes.flatMap fun u => axes.filterMap fun v =>
      let c : Chart := ⟨add origin (scale elapsed drift),u,v,drift,0,0⟩
      if valid c then some c else none

structure Limits where
  x : Int := 0
  y : Int := 0
  ceiling : Option Int := none
  deriving Inhabited,Repr

def stepBound (q : P) (c : Chart) (d : Int) (target : HashMap P Unit)
    (src : Limits) (reverse : Bool) : Limits :=
  let i := ix c q
  let j := iy c q
  let s := if reverse then q else add q c.drift
  let k := if reverse then -1 else (1:Int)
  let missing := fun u => !target.contains (add s (scale k u))
  let ax := if missing (scale (dir i) c.u) then max src.x (idx i+d) else src.x
  let ay := if missing (scale (dir j) c.v) then max src.y (idx j+d) else src.y
  let limit := idx i+idx j
  let upper := if target.contains s then src.ceiling else some (min (src.ceiling.getD limit) limit)
  ⟨ax,ay,upper⟩

def infer (c : Chart) (a b : Picture) : Option Chart := do
  let am := HashMap.unitOfList a
  let bm := HashMap.unitOfList b
  let x := a.foldl (fun z u => stepBound u c 1 bm z false) ⟨c.hx,c.hy,none⟩
  let y := b.foldl (fun z u => stepBound (sub u c.drift) c 0 am z true) x
  if let some cap := y.ceiling then guard (y.x+y.y+4 < cap)
  return {c with hx:=y.x,hy:=y.y}

def propose (frames : Snapshots) (i j p : Nat) (o : P) (elapsed start : Nat)
    (cuts : List Layer.Cut) : List Geometry :=
  let vs := speeds (atTime frames i) (atTime frames j) p
  (fitBases vs o elapsed).filterMap fun c => do
    let z ← (List.range p).foldlM
      (fun prev r => infer prev (atTime frames (i+r)) (atTime frames (j+r))) c
    return if cuts.isEmpty then .chart z start p else .layers z cuts start p

-- Detect isolated translating parts from the outside in. The proof
-- checker later requires a velocity bound and a full cyclic check.
def gap (d : P) : Picture → Option Int
  | [] | [_] => none
  | a::b::ys =>
    if Layer.proj d b + 2*one d < Layer.proj d a then some (Layer.proj d a)
    else gap d (b::ys)

def cut? (a b : Picture) (p : Nat) : Option Layer.Cut :=
  let target := HashMap.unitOfList b
  (dirs 1).findSome? fun d => do
    let level ← gap d (a.mergeSort (greater d))
    let v := sub (extreme d b) (extreme d a)
    guard (inside v p)
    let cut : Layer.Cut := ⟨d,level,v,none⟩
    let high := Layer.top cut a
    let batch := high.map (fun q => add q v)
    guard (!high.isEmpty && batch.all target.contains)
    guard (connects high batch p)
    return cut

-- Screen the pair of already observed endpoints before simulating two
-- independent copies of the residual period. This is only a proposal
-- heuristic; verification always uses the original initial board.
def fitRows (x y : Picture) (p : Nat) (charts : List Chart) : List Chart :=
  let screened := charts.filterMap (fun c => infer c x y)
  if screened.isEmpty then [] else
  let h := (history x (2*p)).toArray
  screened.filterMap fun c =>
    (List.range p).foldlM (fun prev r => infer prev (atTime h r) (atTime h (p+r))) c

def peel (a b : Picture) (s p : Nat) (cuts : List Layer.Cut) : Nat → List Geometry
  | 0 => []
  | fuel+1 =>
    match cut? a b p with
    | none => []
    | some c =>
      let x := Layer.rest c a
      let high := HashMap.unitOfList (Layer.top c a)
      let y := b.filter fun k => !high.contains (sub k c.delta)
      let more := cuts ++ [c]
      let viable := fitRows x y p (fitBases (speeds x y p) (centre x) 0)
      viable.map (fun z => .layers z more s p) ++ peel x y s p more fuel

-- Try the union of all small independently translating components first.
-- Dropping slower components can restore a lattice damaged by over-splitting.
def touching (c : Layer.Cut) : Layer.Cut :=
  { c with path := c.path.map (fun s => {s with contact := true}) }

-- Use the phase of a period that would coincide with time zero. A
-- failed match only discards this anchor, never a verified recurrence.
def earlierCentre (initial current : Picture) (parts : List Components.Flight)
    (s p : Nat) : Option P := do
  guard (s > 0 && p > 0)
  let phase := (p-s%p)%p
  let turns := (s+phase)/p
  let body ← parts.foldlM (fun xs f => do
    let cells := current.filter (Components.select f.box)
    let prev := (simulate cells phase).map (fun q => sub q (scale turns f.v))
    let available := HashMap.unitOfList xs
    guard (!prev.isEmpty && prev.all available.contains)
    let used := HashMap.unitOfList prev
    return xs.filter (fun q => !used.contains q)) initial
  guard (!body.isEmpty)
  return centre body

-- Integer division gives a boundary cell to one of the two half-open
-- tiles. A reversal therefore can affect the result of cap inference.
def axes (c : Chart) : List Chart :=
  [c,{c with u:=c.v, v:=scale (-1) c.u},
    {c with u:=scale (-1) c.u, v:=scale (-1) c.v},
    {c with u:=scale (-1) c.v, v:=c.u}]

def fitParts (initial a b : Picture) (s p : Nat)
    (parts : List Components.Flight) : List Chart :=
  let core := a.filter fun z => !parts.any (fun f => Components.select f.box z)
  if core.isEmpty then [] else
  let moved := HashMap.unitOfList (parts.flatMap fun f =>
    (a.filter (Components.select f.box)).map fun q => add q f.v)
  let next := b.filter (fun z => !moved.contains z)
  let vs := speeds core next p
  let o := centre core
  let past := earlierCentre initial a parts s p
  let extra := past.toList.flatMap fun z =>
    (fitBases vs z (s/p)).filter (fun c => c.origin != o)
  let charts := (fitBases vs o 0 ++ extra).flatMap axes
  fitRows core next p charts

def trackFit (initial a b : Picture) (s p : Nat)
    (parts : List Components.Flight) : List Geometry :=
  (fitParts initial a b s p parts).flatMap fun c =>
    match parts.mapM (Components.plan c) with
    | some cuts =>
      let strict := Geometry.layers c cuts s p
      let joint := Geometry.layers c (cuts.map touching) s p
      if cuts.any (fun l => l.path.any (fun z => Layer.slope z != 0))
        then [joint,strict] else [strict,joint]
    | none => []

-- Branches delay component detection. Within a branch each choice of
-- removed components is fitted only if the previous ones did not verify.
abbrev Batch := Unit → List Geometry
abbrev Branch := Unit → List Batch

def trackBatches (adj : P → Picture) (initial a b : Picture) (s p : Nat) : List Batch :=
  let fs := Components.flights adj a b p
  if fs.isEmpty then [] else
  let fronts := (List.range (min 8 (fs.length-1))).map (fun i => fs.take (i+1))
  (fs :: (fronts ++ fs.tail.map (fun f => [f]))).map fun parts =>
    fun _ => trackFit initial a b s p parts

def plans (xs : Picture) (horizon : Nat) (fs : Snapshots) : List Branch :=
  let o := centre xs
  ((candidates fs).take 6).flatMap fun p =>
    let s := horizon-2*p
    let a := atTime fs s
    let b := atTime fs (s+p)
    let base : Branch := fun _ => [
      fun _ => propose fs s (s+p) p o (s/p) s [],
      fun _ => propose fs s (s+p) p (centre (atTime fs 1)) ((s-1)/p) s [],
      fun _ => propose fs s (s+p) p (centre a) 0 s [],
      fun _ => peel a b s p [] 16]
    if p > 512 || a.length > 24000 || b.length > 42000 then [base] else
      [base,fun _ => trackBatches Layer.near xs a b s p,
            fun _ => trackBatches Layer.sites xs a b s p]

def branches (xs : Picture) (horizon : Nat) := plans xs horizon (observe xs horizon)

def batches (xs : List P) (horizon : Nat) : List Batch :=
  (branches xs horizon).flatMap (fun f => f ())

def mine (xs : List P) (horizon : Nat) : List Geometry :=
  (batches xs horizon).flatMap (fun f => f ())

def tryBatches (xs : List P) (fs : List Batch) : Option Program :=
  fs.findSome? fun f => search xs (f ())

theorem batch_eq (xs : List P) (fs : List Batch) :
    tryBatches xs fs = search xs (fs.flatMap (fun f => f ())) := by
  induction fs with
  | nil => rfl
  | cons f fs ih =>
    rw [tryBatches,List.findSome?_cons,List.flatMap_cons,search,search,List.findSome?_append]
    cases List.findSome? (tryOne xs) (f ()) with
    | none => exact ih
    | some w => rfl

def tryBranches (xs : List P) (bs : List Branch) : Option Program :=
  bs.findSome? fun f => tryBatches xs (f ())

theorem branches_eq (xs : List P) (bs : List Branch) :
    tryBranches xs bs = tryBatches xs (bs.flatMap (fun f => f ())) := by
  induction bs with
  | nil => rfl
  | cons f bs ih =>
    rw [tryBranches,List.findSome?_cons,List.flatMap_cons,tryBatches,tryBatches,
      List.findSome?_append]
    cases List.findSome? (fun g : Batch => search xs (g ())) (f ()) with
    | none => exact ih
    | some w => rfl

def solveFrom (xs : Picture) (horizon : Nat) (h : Snapshots) : Option Program :=
  let test := testFrom xs (lookup xs h)
  (plans xs horizon h).findSome? fun group =>
    (group ()).findSome? fun f => (f ()).findSome? test

def solvePoints (xs : Picture) (horizon : Nat) : Option Program :=
  solveFrom xs horizon (observe xs horizon)

theorem solvePoints_eq (xs : Picture) (horizon : Nat) :
    solvePoints xs horizon = tryBranches xs (branches xs horizon) := by
  simp only [solvePoints,solveFrom,testFrom_eq]
  rfl

theorem points_sound {xs : Picture} {n : Nat} {w : Program}
    (h : solvePoints xs n = some w) : Sound xs w := by
  rw [solvePoints_eq,branches_eq,batch_eq] at h
  exact search_sound h

def auto (s : String) (horizon : Nat) : Option Program :=
  if rectangle s then solvePoints (cells s) horizon else none

theorem auto_sound {s : String} {horizon : Nat} {w : Program} (h : auto s horizon = some w) :
    Sound (cells s) w := by
  rw [auto] at h
  split at h
  · exact points_sound h
  · contradiction

theorem auto_complete {s : String} (hs : rectangle s = true) (n : Nat) :
    auto s n = none ↔ ∀ w : Program, forget w ∈ mine (cells s) n → check (cells s) w ≠ true := by
  rw [auto,ite_eq_left hs,solvePoints_eq,branches_eq,batch_eq,search_complete,mine,batches]

#print axioms SuperCA.Discover.batch_eq
#print axioms SuperCA.Discover.branches_eq
#print axioms SuperCA.Discover.solvePoints_eq
#print axioms SuperCA.Discover.auto_sound
#print axioms SuperCA.Discover.auto_complete
end SuperCA.Discover
