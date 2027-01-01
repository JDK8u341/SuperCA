import Auto
import Dense
import Dimensions
set_option autoImplicit false
namespace SizeCases
open Space Region Region.Layer SuperCA SuperCA.Discover FromScratch

-- User-supplied dimensions are checked even on rows and columns with no
-- live cells. Transposing a non-square extent must be rejected.
theorem sizes : (Extent.mk 25 35).matches narrow = true ∧
    (Extent.mk 35 25).matches narrow = false ∧
    (Extent.mk 64 64).matches narrow = false ∧
    readSize "25x35" = some ⟨25,35⟩ ∧ readSize "64" = some ⟨64,64⟩ ∧
    readSize "0x1" = none ∧ readSize "4097x1" = none := by native_decide

theorem smallEscape : (Extent.mk 3 1).matches "OOO" = true ∧
    run (live (cells "OOO")) 1 1 (-1) = true ∧ run (live (cells "OOO")) 1 1 1 = true := by
  native_decide

def offset : P := ⟨-20,-15⟩
theorem start : sameLive (distinct (cells narrow))
    (DenseA.initial.map fun q => add q offset) = true := by native_decide

theorem translated (t : Nat) : run (live (cells narrow)) t =
    shift offset (run (live DenseA.initial) t) := by
  have h := sameLive_sound (distinctND _) start
  rw [live_distinct,live_map] at h
  rw [h,move_run]

theorem changed : (cells spark).length = 188 ∧ DenseA.initial.length = 187 ∧
    sameLive (simulate (cells spark) 1) (simulate DenseA.initial 1) = true := by native_decide

theorem afterOne (t : Nat) : run (live (cells spark)) (1+t) =
    run (live DenseA.initial) (1+t) := by
  have h := sameLive_sound (simND _ _) changed.2.2
  rw [simCorrect,simCorrect] at h
  rw [run_add,run_add,h]

def early (s : String) := (history (distinct (cells s)) 64).toArray

theorem missed : (propose (early spark) 56 60 4 (centre (cells spark)) 14 56 []).isEmpty =
    true := by native_decide

theorem fixed : Population (run (live (cells spark)) (2^64-1))
    85070591730234616004194232410763690221 := (correct eighth).2

theorem small : Population (run (live (cells narrow)) (2^64-1))
    85070591730234616004194232410763690221 := (correct ninth).2

#print axioms translated
#print axioms afterOne
#print axioms small
#print axioms fixed
end SizeCases
