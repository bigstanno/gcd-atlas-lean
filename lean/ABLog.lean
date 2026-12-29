import ABBase
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

noncomputable section
namespace Pairing.Work.Growth
open Finset

set_option maxHeartbeats 800000

private theorem abStepUpper {x : ℝ} (hx : 0 < x) :
    x * (Real.log (x+1) - Real.log x) ≤ 1 := by
  have h := Real.log_le_sub_one_of_pos (show 0 < (x+1)/x by positivity)
  rw [Real.log_div (by positivity) hx.ne'] at h
  have hb := mul_le_mul_of_nonneg_left h hx.le
  have he : x * ((x + 1) / x - 1) = 1 := by field_simp; ring
  exact hb.trans_eq he

/-- The first term of the odd series for half the log-ratio. -/
private theorem abStepLower {x : ℝ} (hx : 0 < x) :
    1 ≤ (x+1/2) * (Real.log (x+1) - Real.log x) := by
  have h₁ : 1/(2*x+1) < 1 := (div_lt_one (by positivity)).mpr (by linarith)
  have h := Real.sum_range_le_log_div (by positivity) h₁ 1
  have he : (1 + 1/(2*x+1)) / (1 - 1/(2*x+1)) = (x+1)/x := by
    apply (div_eq_iff (sub_pos.mpr h₁).ne').mpr
    field_simp
    ring
  rw [he, Real.log_div (by positivity) hx.ne'] at h
  simp only [sum_range_one, mul_zero, zero_add, pow_one, Nat.cast_zero, div_one] at h
  have hk := (div_le_iff₀ (by positivity)).mp h
  linarith only [hk]

theorem abSumLoStrong {m : ℕ} (hm : 1 ≤ m) :
    (m:ℝ)*Real.log m - m + 1 ≤ abSum m := by
  induction m, hm using Nat.le_induction with
  | base => norm_num [abSum, abLog]
  | succ m hm ih =>
    have hp : (0:ℝ) < m := by exact_mod_cast (show 0 < m by omega)
    rw [abSum, sum_range_succ, ← abSum, abLog]
    simp only [Nat.cast_succ]
    linarith only [ih, abStepUpper hp]

theorem abSumLo {m : ℕ} (hm : 1 ≤ m) :
    (m:ℝ)*Real.log m - m ≤ abSum m := by
  linarith only [abSumLoStrong hm]

theorem abSumHi {m : ℕ} (hm : 1 ≤ m) :
    abSum m ≤ (m:ℝ)*Real.log m - m + (1 + Real.log m / 2) := by
  induction m, hm using Nat.le_induction with
  | base => norm_num [abSum, abLog]
  | succ m hm ih =>
    have hp : (0:ℝ) < m := by exact_mod_cast (show 0 < m by omega)
    rw [abSum, sum_range_succ, ← abSum, abLog]
    simp only [Nat.cast_succ]
    linarith only [ih, abStepLower hp]

private theorem abLogThree : 1 ≤ Real.log 3 := by
  have h := Real.sum_range_le_log_div (x := 1/2) (by norm_num) (by norm_num) 1
  norm_num at h
  linarith only [h]

private theorem abSqLo {m : ℕ} (hm : 2 ≤ m) :
    (m:ℝ)*(Real.log m)^2 - 2*m*Real.log m + 2*m - 2 ≤ abSq m := by
  induction m, hm using Nat.le_induction with
  | base =>
    have h1 := abStepLower (x := 1) (by norm_num)
    have h2 := abStepUpper (x := 1) (by norm_num)
    norm_num [abSq, abLog, sum_range_succ] at h1 h2 ⊢
    have ha : 2/3 ≤ Real.log 2 := by linarith only [h1]
    nlinarith only [ha, mul_nonneg (sub_nonneg.mpr ha) (sub_nonneg.mpr h2)]
  | succ m hm ih =>
    have h2 : (2:ℝ) ≤ m := by exact_mod_cast hm
    have hp : (0:ℝ) < m := by linarith only [h2]
    have hl : 1 ≤ Real.log (m+1 : ℝ) :=
      abLogThree.trans (Real.log_le_log (by norm_num) (by linarith only [h2]))
    rw [abSq, sum_range_succ, ← abSq, abLog]
    simp only [Nat.cast_succ]
    linarith only [ih,
      mul_nonneg (sub_nonneg.mpr (abStepUpper hp)) (sub_nonneg.mpr hl),
      mul_nonneg hp.le (sq_nonneg (Real.log (m+1 : ℝ) - Real.log m))]

theorem abVarStrong {m : ℕ} (hm : 2 ≤ m) :
    (m:ℝ)^2 - (m:ℝ)*((Real.log m)^2 + Real.log m) - (1 + Real.log m / 2)^2 ≤
      abCross m abLog abLog := by
  have h : 0 ≤ abSum m := by
    refine sum_nonneg fun i _ => Real.log_nonneg ?_
    exact_mod_cast (show 1 ≤ i+1 by omega)
  have hsq := pow_le_pow_left₀ h (abSumHi (show 1 ≤ m by omega)) 2
  have h₂ := mul_le_mul_of_nonneg_left (abSqLo hm) (Nat.cast_nonneg (α:=ℝ) m)
  unfold abCross
  simp only [← sq]
  change _ ≤ (m:ℝ)*abSq m - (abSum m)^2
  linarith only [hsq, h₂]

theorem abVar {m : ℕ} (hm : 2 ≤ m) :
    (m:ℝ)^2 - (m:ℝ)*((Real.log m)^2+2*Real.log m+2) ≤ abCross m abLog abLog := by
  have h₂ : (2:ℝ) ≤ m := by exact_mod_cast hm
  have hl := Real.log_nonneg (x := m) (by linarith only [h₂])
  have hu := Real.log_le_sub_one_of_pos (x := m) (by linarith only [h₂])
  have h : 0 ≤ 2*(m:ℝ)-(1 + Real.log m/2) := by linarith only [h₂,hu]
  linarith only [abVarStrong hm, mul_nonneg h (show 0 ≤ 1 + Real.log m/2 by positivity)]

#print axioms abSumLoStrong
#print axioms abSumLo
#print axioms abSumHi
#print axioms abVarStrong
#print axioms abVar

end Pairing.Work.Growth
