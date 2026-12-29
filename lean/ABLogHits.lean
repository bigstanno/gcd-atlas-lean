import ABLog
import ABDiv

noncomputable section
namespace Pairing.Work.Growth
open Finset

set_option maxHeartbeats 600000

/-- A coarse upper bound from the largest log in the sum. -/
theorem abSumBound {m : ℕ} (hm : 2 ≤ m) :
    abSum m ≤ (m:ℝ) * Real.log (↑(m+1 : ℕ) : ℝ) := by
  have hp : (0:ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  calc
    abSum m ≤ ∑ _i ∈ range m, Real.log m := by
      refine sum_le_sum fun i hi => ?_
      unfold abLog
      exact Real.log_le_log (by positivity)
        (by exact_mod_cast (show i+1 ≤ m from mem_range.mp hi))
    _ = (m:ℝ)*Real.log m := by rw [sum_const, card_range, nsmul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (Real.log_le_log hp (by exact_mod_cast Nat.le_succ m)) hp.le

/-- The number of multiples cancels the small-sample denominator.
    No restriction on d is needed, even for the zero divisor. -/
theorem abLogHits {m : ℕ} (hm : 2 ≤ m) (d : ℕ) :
    abCross m abLog (abHit d) ≤ (m:ℝ) * (1 + Real.log (↑(m+1 : ℕ) : ℝ) / 2) := by
  rw [abCross, abHitsLog, abHits, ← abSum]
  let k := m / d
  have hp : (0:ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  by_cases hz : m / d = 0
  · rw [hz]
    have hx : 0 ≤ Real.log (↑(m+1 : ℕ) : ℝ) :=
      Real.log_nonneg (by exact_mod_cast (show 1 ≤ m+1 by omega))
    simp only [abSum, range_zero, sum_empty, Nat.cast_zero, zero_mul, mul_zero,
      add_zero, sub_zero]
    positivity
  have hk : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr hz
  have hd : d ≠ 0 := by
    intro h
    simp [h] at hz
  have kp : (0:ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  have dp : (0:ℝ) < d := by exact_mod_cast (Nat.pos_of_ne_zero hd)
  have hmuls : (d:ℝ)*k ≤ m := by exact_mod_cast Nat.mul_div_le m d
  have h₁ := Real.log_le_log (mul_pos dp kp) hmuls
  rw [Real.log_mul dp.ne' kp.ne'] at h₁
  have h₂ : Real.log k ≤ Real.log (↑(m+1 : ℕ) : ℝ) :=
    Real.log_le_log kp (by exact_mod_cast (Nat.div_le_self m d).trans (Nat.le_succ m))
  have h₃ := mul_le_mul_of_nonneg_left h₁ (mul_pos hp kp).le
  have h₄ := mul_le_mul_of_nonneg_left h₂ hp.le
  have h₅ := mul_le_mul_of_nonneg_left (abSumHi hk) hp.le
  have h₆ := mul_le_mul_of_nonneg_right (abSumLo (show 1 ≤ m by omega)) kp.le
  change (m:ℝ) * ((k:ℝ)*Real.log d + abSum k) - abSum m * (k:ℝ) ≤ _
  linarith only [h₃,h₄,h₅,h₆]

#print axioms abSumBound
#print axioms abLogHits

end Pairing.Work.Growth
