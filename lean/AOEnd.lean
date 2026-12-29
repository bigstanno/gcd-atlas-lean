import AOBudget
noncomputable section
namespace Pairing.Work.Growth
open Finset
set_option maxHeartbeats 2100000
variable {n d e r g : ℕ} {a : ℝ}

theorem aoEndEq (hd : d ∈ Icc 2 (n-1)) : (n-1)/aoEnd n d = (n-1)/d := by
  have h := aoEndLe hd
  obtain ⟨l,u⟩ := mem_Icc.mp hd
  refine le_antisymm (Nat.div_le_div_left h (by omega)) ?_
  apply (Nat.le_div_iff_mul_le (by omega : 0 < aoEnd n d)).mpr
  exact Nat.mul_div_le _ _

#print axioms aoEndEq
end Pairing.Work.Growth
