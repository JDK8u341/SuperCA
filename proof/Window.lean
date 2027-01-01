import Dump
set_option autoImplicit false
namespace SuperCA
open Space Region

def window (b : Board) (x y : Int) (w h : Nat) : List (List Bool) :=
  (List.range h).map fun (j : Nat) =>
    (List.range w).map fun (i : Nat) => b (x+i) (y+j)

def WindowOf (a : List (List Bool)) (b : Board) (x y : Int) (w h : Nat) : Prop :=
  a.length = h ∧ (∀ row ∈ a, row.length = w) ∧
    ∀ i j : Nat, i < w → j < h →
       (a[j]?.bind fun row => row[i]?) = some (b (x+i) (y+j))

theorem window_correct (b : Board) (x y : Int) (w h : Nat) :
    WindowOf (window b x y w h) b x y w h := by
  unfold WindowOf window
  refine ⟨by simp, ?_, ?_⟩
  · intro row hrow
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp hrow
    simp
  · intro i j hi hj
    rw [List.getElem?_map,List.getElem?_range hj,Option.map_some,Option.bind_some,
      List.getElem?_map,List.getElem?_range hi,Option.map_some]

theorem dump_window {s cert doc : String} {t : Nat}
    (ok : Dump.audit s cert doc t = true) (x y : Int) (w h : Nat) :
    ∃ d, Dump.read doc = some d ∧
      WindowOf (window (Output.board d.terms) x y w h)
        (run (live (cells s)) t) x y w h := by
  obtain ⟨d,e,_,q,_⟩ := Dump.audit_sound ok
  exact ⟨d,e,by rw [q]; exact window_correct _ _ _ _ _⟩

#print axioms SuperCA.dump_window
end SuperCA
