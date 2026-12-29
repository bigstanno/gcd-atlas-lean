import AHHigh
noncomputable section
namespace Pairing.Work.Growth
set_option maxHeartbeats 1500000

private theorem aiHighLogTen : Real.log 10 ≤ 5/2 := by
  have e : (27:ℝ)/10 ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have t : (10:ℝ)^2 ≤ (Real.exp 1)^5 :=
    le_trans (by norm_num : (10:ℝ)^2 ≤ (27/10:ℝ)^5) (pow_le_pow_left₀ (by norm_num) e 5)
  have l := Real.log_le_log (by norm_num) t
  rw [Real.log_pow,Real.log_pow,Real.log_exp] at l
  push_cast at l
  linarith only [l]

/-- A tangent bound for log at x^(3/10) = 10^6. -/
private theorem aiHighLog {x : ℝ} (hx : 10^22 ≤ x) :
    16 * (2048*(1+Real.log x)) < x^(3/10:ℝ) := by
  have px : 0 < x := lt_of_lt_of_le (by norm_num) hx
  have root : 3900000 ≤ x^(3/10:ℝ) := by
    apply (pow_le_pow_iff_left₀ (by norm_num : (0:ℝ) ≤ 3900000)
      (by positivity : 0 ≤ x^(3/10:ℝ)) (by decide : (10:ℕ) ≠ 0)).mp
    rw [← Real.rpow_mul_natCast px.le,
      show (3/10:ℝ)*(↑(10:ℕ):ℝ) = (↑(3:ℕ):ℝ) by norm_num, Real.rpow_natCast]
    exact le_trans (by norm_num : (3900000:ℝ)^10 ≤ (10^22)^3)
      (pow_le_pow_left₀ (by norm_num) hx 3)
  have t := Real.log_le_sub_one_of_pos (by positivity : 0 < x^(3/10:ℝ)/10^6)
  rw [Real.log_div (by positivity) (by positivity),Real.log_rpow px,Real.log_pow] at t
  push_cast at t
  linarith only [t,root,aiHighLogTen]

private theorem aiHighEight {a : ℝ} (lo : 5/12 ≤ a) : (8:ℝ) ≤ (16:ℝ)^(2*a) := by
  calc
    (8:ℝ) = (2:ℝ)^(↑(3:ℕ):ℝ) := by rw [Real.rpow_natCast]; norm_num
    _ ≤ (2:ℝ)^((↑(4:ℕ):ℝ)*(2*a)) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (by push_cast; linarith)
    _ = _ := by rw [Real.rpow_natCast_mul (by norm_num : (0:ℝ)≤2)]; norm_num

/-- Interpolation on the closed upper strip after clearing the null denominator. -/
theorem aiHigh {x : ℝ} (hx : 10^22 ≤ x) {a : ℝ} (lo : 5/12 ≤ a) (hi : a ≤ 1/2) :
    2 * (x^2 * (2048*(1+Real.log x)/x^3)^(2*a)) < (1/4)*x^(1-3*a) := by
  have px : 0 < x := lt_of_lt_of_le (by norm_num) hx
  have one : 1 ≤ x := le_trans (by norm_num) hx
  have lg := Real.log_nonneg one
  have range : 2*a ∈ Set.Ioc (0:ℝ) 1 := ⟨by linarith only [lo],by linarith only [hi]⟩
  have num : 8*(2048*(1+Real.log x))^(2*a) < x^(3*a-1) := by
    calc
      _ ≤ (16:ℝ)^(2*a)*(2048*(1+Real.log x))^(2*a) :=
        mul_le_mul_of_nonneg_right (aiHighEight lo) (by positivity)
      _ = (16*(2048*(1+Real.log x)))^(2*a) :=
        (Real.mul_rpow (by norm_num : (0:ℝ)≤16) (by positivity)).symm
      _ < (x^(3/10:ℝ))^(2*a) :=
        Real.rpow_lt_rpow (by positivity) (aiHighLog hx) range.1
      _ ≤ _ := by
        rw [← Real.rpow_mul px.le]
        exact Real.rpow_le_rpow_of_exponent_le one (by linarith only [lo])
  have mid : 8*(2048*(1+Real.log x))^(2*a)*x^2 < x^(1-3*a)*(x^3)^(2*a) := by
    refine (mul_lt_mul_of_pos_right num (by positivity : 0 < x^2)).trans_eq ?_
    rw [← Real.rpow_two, ← Real.rpow_add px, ← Real.rpow_natCast_mul px.le,
      ← Real.rpow_add px]
    congr 1
    push_cast
    ring
  rw [Real.div_rpow (by positivity) (by positivity), ← mul_div_assoc, ← mul_div_assoc,
    div_lt_iff₀ (by positivity)]
  linarith only [mid]

#print axioms aiHigh
end Pairing.Work.Growth
