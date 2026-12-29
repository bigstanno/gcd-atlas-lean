import AHScalar

noncomputable section
namespace Pairing.Work.Growth
set_option maxHeartbeats 1300000

private theorem ahLogTen : Real.log 10 ≤ 5/2 := by
  have h := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 5/4)
  rw [show (10:ℝ) = 5/4 * 2^3 by norm_num,
      Real.log_mul (by norm_num) (by norm_num), Real.log_pow]
  push_cast
  linarith only [h, Real.log_two_lt_d9]

/-- A fortieth root converts the lower bound on x to an integer power of ten. -/
private theorem ahTenths {x : ℝ} (hx : 10^40 ≤ x) (k : ℕ) :
    (10:ℝ)^k ≤ x^((k:ℝ)/40) := by
  refine (le_of_eq ?_).trans (Real.rpow_le_rpow (by norm_num) hx
    (show 0 ≤ (k:ℝ)/40 by positivity))
  rw [← Real.rpow_natCast_mul (by norm_num),
    show (↑(40:ℕ):ℝ) * ((k:ℝ)/40) = k by push_cast; ring, Real.rpow_natCast]

/-- The tangent to log at x^(1/10) = 10000 gives a uniform majorant. -/
private theorem ahLogExplicit {x : ℝ} (hx : 10^40 ≤ x) :
    10000*(1+Real.log x) ≤ 101*x^(1/10:ℝ) := by
  have xp : 0 < x := lt_of_lt_of_le (by norm_num) hx
  have h := Real.log_le_sub_one_of_pos (by positivity : 0 < x^(1/10:ℝ)/10^4)
  rw [Real.log_div (by positivity) (by positivity),Real.log_rpow xp,Real.log_pow] at h
  push_cast at h
  have t := ahTenths hx 4
  rw [show (↑(4:ℕ):ℝ)/40 = 1/10 by norm_num] at t
  linarith only [h,ahLogTen,t]

/-- k counts the additional decimal places of saving beyond the
worst endpoint a=9/20. -/
private theorem ahError {x a : ℝ} (hx : 10^40 ≤ x) (k : ℕ)
    (ha : 2*a + 1/10 + (k:ℝ)/40 ≤ 1) :
    64*x^(2*a)*(1+Real.log x)/x ≤ 64*101/(10000*(10:ℝ)^k) := by
  have xp : 0 < x := lt_of_lt_of_le (by norm_num) hx
  have t : x^(2*a)*x^(1/10:ℝ)*10^k ≤ x := by
    refine (mul_le_mul_of_nonneg_left (ahTenths hx k) (by positivity)).trans ?_
    rw [← Real.rpow_add xp,← Real.rpow_add xp]
    exact (Real.rpow_le_rpow_of_exponent_le (show 1 ≤ x by linarith) ha).trans_eq
      (Real.rpow_one x)
  have b := mul_le_mul_of_nonneg_left (ahLogExplicit hx)
    (by positivity : 0 ≤ x^(2*a)*(10:ℝ)^k)
  rw [div_le_div_iff₀ xp (by positivity)]
  linarith only [b,t]

private theorem ahSmallGap {a b e : ℝ} (hb : 0 ≤ b) (lo : b ≤ a)
    (hi : a ≤ 9/20) (he : e+1/10^12 ≤ b^2/10) :
    (1-2*a)^2 ≤ (1-e-1/10^12)*(1-a)^4 := by
  have h1 := pow_le_pow_left₀ hb lo 2
  have h2 := mul_le_mul_of_nonneg_left
    (show 1/10 ≤ 2-4*a+a^2 by linarith [sq_nonneg a]) (sq_nonneg a)
  have h3 := pow_le_pow_left₀ (show 0 ≤ 1-a by linarith)
    (show 1-a ≤ 1 by linarith) 4
  have h4 := mul_le_mul_of_nonneg_right he (show 0 ≤ (1-a)^4 by positivity)
  have h5 := mul_le_mul_of_nonneg_left h3 (show 0 ≤ b^2/10 by positivity)
  linarith only [h1,h2,h4,h5]

private theorem ahLargeGap {a : ℝ} (lo : 2/5 ≤ a) (hi : a ≤ 9/20) :
    (1-2*a)^2 ≤ (1-2/3-1/10^12)*(1-a)^4 := by
  have b : 1-2*a ≤ 5/9*(1-a)^2 := by
    linarith only [lo,sq_nonneg (a-2/5)]
  have h := pow_le_pow_left₀ (show 0 ≤ 1-2*a by linarith) b 2
  linarith only [h,show 0 ≤ (1-a)^4 by positivity]

private theorem ahLift {x a e : ℝ} (hx : 10^40 ≤ x) (hi : a ≤ 9/20) (ep : 0 ≤ e)
    (bound : 64*x^(2*a)*(1+Real.log x)/x ≤ e)
    (gap : (1-2*a)^2 ≤ (1-e-1/10^12)*(1-a)^4) :
    x^2 * (1-2*a)^2 < (x-1)*(x-2)*(1-a)^4 * (1-64*x^(2*a)*(1+Real.log x)/x) := by
  have xp : 0 < x := by linarith
  have ap : 0 < 1-a := by linarith
  have h : x^2*(1-e-1/10^12) < (x-1)*(x-2)*(1-e) := by
    have l := mul_pos xp (show 0 < x-3*10^12 by linarith)
    have t := mul_nonneg (show 0 ≤ 3*x-2 by linarith) ep
    linarith only [l,t]
  have t : 0 ≤ (x-1)*(x-2)*(1-a)^4 :=
    mul_nonneg (mul_nonneg (by linarith) (by linarith)) (by positivity)
  refine (mul_le_mul_of_nonneg_left gap (sq_nonneg x)).trans_lt ?_
  refine lt_of_lt_of_le ?_ (mul_le_mul_of_nonneg_left
    (sub_le_sub (le_refl 1) bound) t)
  linarith only [mul_lt_mul_of_pos_right h (pow_pos ap 4)]

/-- Effective threshold on the lower strip. Narrower exponent ranges
give stronger power savings and compensate for the smaller polynomial gap. -/
theorem ahExplicit {n : ℕ} (hn : 10^40 ≤ n) {a : ℝ}
    (lo : 1/2048 ≤ a) (hi : a ≤ 9/20) :
    (n:ℝ)^2 * (1-2*a)^2 < ((n:ℝ)-1)*((n:ℝ)-2) * (1-a)^4 *
      (1-64*((n:ℝ)^(2*a))*(1+Real.log n)/(n:ℝ)) := by
  have h : (10:ℝ)^40 ≤ n := by exact_mod_cast hn
  rcases le_total a (3/10) with u|l
  · refine ahLift h hi (by norm_num : (0:ℝ) ≤ 1/10^10)
      ((ahError h 12 ?_).trans (by norm_num)) (ahSmallGap (by norm_num) lo hi (by norm_num))
    push_cast
    linarith
  rcases le_total a (2/5) with u|b
  · refine ahLift h hi (by norm_num : (0:ℝ) ≤ 1/1000)
      ((ahError h 4 ?_).trans (by norm_num)) (ahSmallGap (by norm_num) l hi (by norm_num))
    push_cast
    linarith
  · refine ahLift h hi (by norm_num : (0:ℝ) ≤ 2/3)
      ((ahError h 0 ?_).trans (by norm_num)) (ahLargeGap b hi)
    push_cast
    linarith

#print axioms ahExplicit
end Pairing.Work.Growth
