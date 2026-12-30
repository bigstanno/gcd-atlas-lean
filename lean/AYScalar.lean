import AEScore

noncomputable section
namespace Pairing.Work.Growth.PrimeLarge
open Finset
set_option maxHeartbeats 5200000
set_option maxRecDepth 8000

def recip (i : ℕ) : ℝ := ((i:ℝ)+1)⁻¹
def H (m : ℕ) := ∑ i ∈ range m, recip i
def X (m : ℕ) := Arrival.cross m recip

private theorem start : 8 * H 104 ≤ (104 : ℝ) ∧ 4 * X 104 < (104 : ℝ)-1 := by
  norm_num [H, X, Arrival.cross, recip, sum_range_succ]

private theorem step (m : ℕ) : X (m+1) = X m + 2 * H m * recip m := by
  unfold X Arrival.cross H
  rw [sum_range_succ,sum_range_succ (f:=fun i => recip i ^ 2)]
  ring

/-- Exact finite comparison. Both sums are over distinct ordered pairs. -/
theorem margin {m : ℕ} (hm : 104 ≤ m) : 4 * X m < (m:ℝ)-1 := by
  suffices 8 * H m ≤ (m:ℝ) ∧ 4 * X m < (m:ℝ)-1 from this.2
  induction m,hm using Nat.le_induction with
  | base => simpa using start
  | succ m hm ih =>
    have h : (104:ℝ) ≤ m := by exact_mod_cast hm
    have p : 0 < (m:ℝ)+1 := by linarith
    have eps : 8 * recip m ≤ 1 := (mul_inv_le_iff₀ p).mpr (by linarith)
    have shift : 8 * H m * recip m ≤ 1 := (mul_inv_le_iff₀ p).mpr (by linarith [ih.1])
    have mH : H (m+1) = H m + recip m := sum_range_succ _ _
    rw [mH, step, Nat.cast_succ]
    constructor
    · linarith [ih.1]
    · linarith [ih.2]

#print axioms margin
end Pairing.Work.Growth.PrimeLarge
