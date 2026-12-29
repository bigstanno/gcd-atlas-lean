import ACSecond
import ABLog

namespace Pairing.Work.Growth
open Finset
set_option maxHeartbeats 1000000

private theorem adPrefix {m : ℕ} {x : ℝ} (hx : 0 < x) (hm : 1 ≤ m) (h : (m:ℝ) ≤ x) :
    ∑ i ∈ range m, max (Real.log (x / ((i:ℝ)+1))) 0 ≤ x := by
  have mp : (0:ℝ) < m := by exact_mod_cast hm
  have eq : ∑ i ∈ range m, max (Real.log (x / ((i:ℝ)+1))) 0 =
      (m:ℝ)*Real.log x - abSum m := by
    calc
      _ = ∑ i ∈ range m, (Real.log x - abLog i) := by
        apply sum_congr rfl
        intro i hi
        have hle : (i:ℝ)+1 ≤ x := le_trans
          (by exact_mod_cast (show i+1 ≤ m from mem_range.mp hi) : (i:ℝ)+1 ≤ m) h
        have nonneg := Real.log_nonneg ((one_le_div (by positivity : 0 < (i:ℝ)+1)).mpr hle)
        rw [max_eq_left nonneg, Real.log_div hx.ne' (by positivity), abLog, Nat.cast_succ]
      _ = _ := by rw [sum_sub_distrib, sum_const, card_range, nsmul_eq_mul, abSum]
  have a := Real.log_le_sub_one_of_pos (div_pos hx mp)
  rw [Real.log_div hx.ne' mp.ne'] at a
  have b := mul_le_mul_of_nonneg_left a mp.le
  rw [mul_sub (m:ℝ) (x/m), mul_div_cancel₀ x mp.ne'] at b
  rw [eq]
  linarith only [b,abSumLo hm]

/-- A shifted finite sum of positive log parts is bounded by its scale. -/
theorem adSingle (m : ℕ) {x : ℝ} (hx : 0 < x) :
    ∑ i ∈ range m, max (Real.log (x / ((i:ℝ)+1))) 0 ≤ x := by
  induction m with
  | zero => simpa using hx.le
  | succ m ih =>
    by_cases h : ((m+1 : ℕ):ℝ) ≤ x
    · exact adPrefix hx (by omega) h
    · rw [Nat.cast_succ, not_le] at h
      have nonpos := Real.log_nonpos (div_nonneg hx.le (by positivity : 0 ≤ (m:ℝ)+1))
        ((div_le_one (by positivity)).mpr h.le)
      rw [sum_range_succ, max_eq_right nonpos, add_zero]
      exact ih

/-- Above index eight every outer row vanishes. The remaining harmonic
sum through eight is strictly below three. -/
theorem adDouble (m : ℕ) {x : ℝ} (hx : 0 < x) (hu : x ≤ 8) :
    ∑ i ∈ range m, ∑ j ∈ range m,
      max (Real.log (x / (((i:ℝ)+1)*((j:ℝ)+1)))) 0 ≤ 3*x := by
  let row := fun i : ℕ => ∑ j ∈ range m,
      max (Real.log (x / (((i:ℝ)+1)*((j:ℝ)+1)))) 0
  have tail : (∑ i ∈ range (min m 8), row i) = ∑ i ∈ range m, row i := by
    apply sum_subset (range_mono (min_le_left m 8))
    intro i hi cut
    rw [mem_range, not_lt] at cut
    rw [mem_range] at hi
    have big : (8:ℝ) ≤ (i:ℝ) := by exact_mod_cast (show 8 ≤ i by omega)
    unfold row
    apply sum_eq_zero
    intro j _
    have bound : x ≤ ((i:ℝ)+1)*((j:ℝ)+1) :=
      hu.trans (by nlinarith [show (0:ℝ) ≤ i * (j:ℝ) from by positivity])
    exact max_eq_right (Real.log_nonpos (by positivity) ((div_le_one (by positivity)).mpr bound))
  change (∑ i ∈ range m, row i) ≤ 3*x
  rw [← tail]
  calc
    _ ≤ ∑ i ∈ range (min m 8), x / ((i:ℝ)+1) := by
      apply sum_le_sum
      intro i _
      unfold row
      simp only [← div_div]
      exact adSingle m (div_pos hx (by positivity))
    _ ≤ ∑ i ∈ range 8, x / ((i:ℝ)+1) :=
      sum_le_sum_of_subset_of_nonneg (range_mono (min_le_right m 8)) (fun _ _ _ => by positivity)
    _ ≤ 3*x := by
      norm_num [sum_range_succ]
      linarith only [hx]

#print axioms adSingle
#print axioms adDouble
end Pairing.Work.Growth
