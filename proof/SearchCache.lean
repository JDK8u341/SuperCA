-- The search already has the observed prefix. Use that very same
-- checkpoint to derive weights and to check them. A cache miss follows
-- the definition of simulate, including when a proposed start is too late.
import LocalSearch
set_option autoImplicit false
set_option maxHeartbeats 1800000
namespace SuperCA.Discover
open Region Space Std

abbrev Picture := List P
def history (xs : Picture) : Nat → List Picture
  | 0 => []
  | n+1 => xs :: history (sparseStep xs) n

abbrev Snapshots := Array Picture
def atTime (h : Snapshots) (t : Nat) : Picture := h.getD t []

theorem history_at (xs : List P) (s n i : Nat) (hi : i < n) :
    (history (simulate xs s) n)[i]? = some (simulate xs (s+i)) := by
  induction n generalizing i s with
  | zero => omega
  | succ n ih =>
    cases i with
    | zero => rfl
    | succ i =>
      rw [history,List.getElem?_cons_succ,show s+i.succ=s+1+i by omega]
      exact ih (s+1) i (by omega)

def observe (xs : Picture) (n : Nat) := (history (simulate xs 0) n).toArray

theorem length (xs : Picture) (n : Nat) : (history xs n).length = n := by
  induction n generalizing xs with
  | zero => rfl
  | succ n ih => rw [history,List.length_cons,ih]

theorem history_take (xs : Picture) (n k : Nat) (hk : k ≤ n) :
    (history xs n).take k = history xs k := by
  induction k generalizing xs n with
  | zero => simp [history]
  | succ k ih =>
    cases n with
    | zero => omega
    | succ n => rw [history,List.take_succ_cons,history,ih _ _ (by omega)]

def lookup (xs : Picture) (h : Snapshots) (s : Nat) : Picture :=
  match h[s]? with
  | some a => a
  | none => simulate xs s

theorem lookup_eq (xs : Picture) (n : Nat) : lookup xs (observe xs n) = simulate xs := by
  funext s
  rw [lookup,observe,List.getElem?_toArray]
  by_cases hs : s < n
  · rw [history_at xs 0 n s hs,Nat.zero_add]
  · rw [List.getElem?_eq_none (by rw [length]; omega)]

def testFrom (xs : Picture) (f : Nat → Picture) : Geometry → Option Program
  | .chart c s p =>
    let root := f s
    let w : Spec := ⟨c,s,rows (weigh c) root p⟩
    if valid c && 0 < w.period && loop c (learn c root) root w.weights then
      some (.chart w) else none
  | .layers c cuts s p =>
    let root := f s
    let base := Layer.core root cuts
    let z : Layer.Pack := ⟨⟨c,s,rows (weigh c) (distinct base) p⟩,cuts⟩
    if Layer.test z.body root cuts then some (.layers z) else none
  | other => tryOne xs other

theorem testFrom_eq (xs : Picture) (n : Nat) :
    testFrom xs (lookup xs (observe xs n)) = tryOne xs := by
  rw [lookup_eq]
  funext g
  cases g <;> rfl

#print axioms SuperCA.Discover.testFrom_eq
end SuperCA.Discover
