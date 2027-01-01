-- A single 64 x 64 start. Counts at two times agree for longer than
-- every uint64 time window, then differ by two. No large prefix is stored.
import GeoCases
import GeoMatch
set_option autoImplicit false
set_option maxHeartbeats 2400000
namespace GeoBeyond
open Region Space SuperCA.Geometric GeoCases.First

def leftStart : Nat := 211276857912704796240
def rightStart : Nat := 25564499807437280349600
def common : Nat := 845107431650819185118

theorem longer : 2^64 < common := by decide

theorem certified :
    SuperCA.Geometric.compare initial model 8 9 leftStart rightStart
      845107431650819185080 38 70425619304234932320 70425619304234932318 = true := by
  native_decide

theorem first : FirstDifference (live initial) leftStart rightStart common
    70425619304234932320 70425619304234932318 :=
  compare_ok valid 8 9 leftStart rightStart 845107431650819185080 38 _ _ certified

theorem everyUInt64 (i : UInt64) :
    ∃ n, Population (run (live initial) (leftStart+i.toNat)) n ∧
      Population (run (live initial) (rightStart+i.toNat)) n :=
  first.1 i.toNat (Nat.lt_trans i.toNat_lt longer)

#print axioms GeoBeyond.first
#print axioms GeoBeyond.everyUInt64
end GeoBeyond
