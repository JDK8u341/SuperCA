-- Compare two prefixes of unbounded length. Run the finite check only on
-- the residual fragment after the shorter free run ends.
import GeoReturns
set_option autoImplicit false
set_option maxHeartbeats 2400000
namespace SuperCA.Geometric
open Space Region

def FirstDifference (b : Board) (s t n left right : Nat) : Prop :=
  (∀ i, i < n → ∃ a, Population (run b (s+i)) a ∧ Population (run b (t+i)) a) ∧
  Population (run b (s+n)) left ∧ Population (run b (t+n)) right ∧ left ≠ right

def compare (xs : Pic) (m : Model) (j k s t n extra left right : Nat) :=
  m.epoch j == s && m.epoch k == t && n ≤ m.free j && n ≤ m.free k &&
  (List.range extra).all (fun i => population xs (s+(n+i)) m == population xs (t+(n+i)) m) &&
  population xs (s+(n+extra)) m == left && population xs (t+(n+extra)) m == right &&
  left != right

theorem compare_ok {m : Model} {xs : Pic} (ok : Sound xs m)
    (j k s t n extra left right : Nat)
    (test : compare xs m j k s t n extra left right = true) :
    FirstDifference (live xs) s t (n+extra) left right := by
  simp only [compare,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,List.mem_range,
    beq_iff_eq,bne_iff_ne] at test
  obtain ⟨⟨⟨⟨⟨⟨⟨hs,ht⟩,p⟩,q⟩,same⟩,x⟩,y⟩,ne⟩ := test
  refine ⟨?_,x ▸ ok.size _,y ▸ ok.size _,ne⟩
  intro i hi
  by_cases early : i < n
  · rw [← hs,← ht]
    exact ⟨_,(Model.valid ok.accepted).shared j (by omega),(Model.valid ok.accepted).shared k (by omega)⟩
  · have eq := same (i-n) (by omega)
    rw [Nat.add_sub_of_le (by omega)] at eq
    exact ⟨_,ok.size _,eq.symm ▸ ok.size _⟩

#print axioms SuperCA.Geometric.compare_ok
end SuperCA.Geometric
