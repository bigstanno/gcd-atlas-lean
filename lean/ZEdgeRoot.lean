import PIdentity

noncomputable section
namespace Pairing.Work.Growth
open Board Finset
set_option maxHeartbeats 2200000

/-- Bound reciprocal square roots by the increments of twice the square root. -/
theorem zRootSum (m : ℕ) :
    (∑ i ∈ Finset.range m, (Real.sqrt ((i:ℝ)+1))⁻¹) ≤ 2 * Real.sqrt m := by
  induction m with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, Nat.cast_succ]
    have sp : 0 < Real.sqrt ((n:ℝ)+1) := by positivity
    have step : (Real.sqrt ((n:ℝ)+1))⁻¹ ≤
        2 * (Real.sqrt ((n:ℝ)+1) - Real.sqrt n) := by
      rw [← one_div, div_le_iff₀ sp]
      nlinarith [Real.sq_sqrt (show 0 ≤ (n:ℝ)+1 by positivity),
        Real.sq_sqrt (show 0 ≤ (n:ℝ) by positivity),
        sq_nonneg (Real.sqrt ((n:ℝ)+1) - Real.sqrt n)]
    linarith only [ih,step]

#print axioms zRootSum
end Pairing.Work.Growth
