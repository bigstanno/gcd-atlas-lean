import AKMain

noncomputable section
namespace Pairing.Work.Growth
set_option maxHeartbeats 1300000

private theorem alhLowLogTen : Real.log 10 ≤ 7/3 := by
  have h := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 5/4)
  rw [show (10:ℝ) = 5/4 * 2^3 by norm_num,
      Real.log_mul (by norm_num) (by norm_num), Real.log_pow]
  push_cast
  linarith only [h, Real.log_two_lt_d9]

/-- Tangency of log at x^(1/r)=10^k gives a uniform error bound once
M^r ≤ 10^15. Each exponent interval uses a separate integer certificate. -/
private theorem alhLowError {x a e : ℝ} (hx : 10^15 ≤ x) (r k : ℕ) (M : ℝ)
    (hr : 0 < r) (hp : 0 ≤ M) (hm : M^r ≤ 10^15)
    (ep : 0 ≤ e) (q : 0 ≤ e - 64*(r:ℝ)/10^k)
    (b : 64*(1 + (r:ℝ)*k*(7/3) - r) ≤ (e - 64*(r:ℝ)/10^k)*M)
    (ha : 2*a + 1/(r:ℝ) ≤ 1) :
    64*x^(2*a)*(1+Real.log x)/x ≤ e := by
  have xp : 0 < x := by linarith
  have rp : (0:ℝ) < r := by positivity
  have m : M ≤ x^(1/(r:ℝ)) := by
    apply (pow_le_pow_iff_left₀ hp (by positivity : 0 ≤ x^(1/(r:ℝ))) hr.ne').mp
    rw [← Real.rpow_mul_natCast xp.le,div_mul_cancel₀ _ rp.ne',Real.rpow_one]
    exact hm.trans hx
  have h := Real.log_le_sub_one_of_pos (by positivity : 0 < x^(1/(r:ℝ))/10^k)
  rw [Real.log_div (by positivity) (by positivity),Real.log_rpow xp,Real.log_pow] at h
  have hh := mul_le_mul_of_nonneg_left h rp.le
  rw [mul_sub,← mul_assoc,mul_one_div_cancel rp.ne',one_mul] at hh
  have logBound : 64*(1+Real.log x) ≤ e*x^(1/(r:ℝ)) := by
    have l := mul_le_mul_of_nonneg_left alhLowLogTen (show 0 ≤ (r:ℝ)*k by positivity)
    have u := b.trans (mul_le_mul_of_nonneg_left m q)
    simp only [div_eq_mul_inv] at hh u l ⊢
    linarith only [l,u,hh]
  have t : x^(2*a)*x^(1/(r:ℝ)) ≤ x := by
    rw [← Real.rpow_add xp]
    exact (Real.rpow_le_rpow_of_exponent_le (show 1 ≤ x by linarith) ha).trans_eq
      (Real.rpow_one x)
  rw [div_le_iff₀ xp]
  linarith only [mul_le_mul_of_nonneg_left t ep,
    mul_le_mul_of_nonneg_left logBound (by positivity : 0 ≤ x^(2*a))]

private theorem alhLowMiddle {a : ℝ} (lo : 1/4 ≤ a) (hi : a ≤ 3/8) :
    (1-2*a)^2 ≤ (1-1/8-1/10^12)*(1-a)^4 := by
  have b : 1-2*a ≤ 8/9*(1-a)^2 := by
    linarith only [lo,sq_nonneg (a-1/4)]
  have h := pow_le_pow_left₀ (show 0 ≤ 1-2*a by linarith) b 2
  linarith only [h,show 0 ≤ (1-a)^4 by positivity]

private theorem alhLowSmall {a b e : ℝ} (hb : 0 ≤ b) (lo : b ≤ a)
    (hi : a ≤ 3/8) (he : e+1/10^12 ≤ b^2/10) :
    (1-2*a)^2 ≤ (1-e-1/10^12)*(1-a)^4 := by
  have h1 := pow_le_pow_left₀ hb lo 2
  have h2 := mul_le_mul_of_nonneg_left
    (show 1/10 ≤ 2-4*a+a^2 by linarith [sq_nonneg a]) (sq_nonneg a)
  have h3 := pow_le_pow_left₀ (show 0 ≤ 1-a by linarith)
    (show 1-a ≤ 1 by linarith) 4
  have h4 := mul_le_mul_of_nonneg_right he (show 0 ≤ (1-a)^4 by positivity)
  have h5 := mul_le_mul_of_nonneg_left h3 (show 0 ≤ b^2/10 by positivity)
  linarith only [h1,h2,h4,h5]

private theorem alhLowLarge {a : ℝ} (lo : 1/3 ≤ a) (hi : a ≤ 3/8) :
    (1-2*a)^2 ≤ (1-43/100-1/10^12)*(1-a)^4 := by
  have b : 1-2*a ≤ 3/4*(1-a)^2 := by
    linarith only [lo,sq_nonneg (a-1/3)]
  have h := pow_le_pow_left₀ (show 0 ≤ 1-2*a by linarith) b 2
  linarith only [h,show 0 ≤ (1-a)^4 by positivity]

private theorem alhLowLift {x a e : ℝ} (hx : 10^15 ≤ x) (hi : a ≤ 3/8) (ep : 0 ≤ e)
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

/-- Below 1/8 the extra quarter power absorbs the remaining factor
of 5000 in the error bound at 1/4. -/
private theorem alhLowTiny {x a : ℝ} (hx : 10^15 ≤ x) (ha : a ≤ 1/8) :
    64*x^(2*a)*(1+Real.log x)/x ≤ 1/50000000 := by
  have xp : 0 < x := by linarith
  have x1 : 1 ≤ x := by linarith
  have t : 64*x^(2*(1/4:ℝ))*(1+Real.log x)/x ≤ 1/10^4 :=
    alhLowError hx 2 8 (3*10^7) (by decide) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have m : 5000 ≤ x^(1/4:ℝ) := by
    apply (pow_le_pow_iff_left₀ (by norm_num : (0:ℝ) ≤ 5000)
      (by positivity : 0 ≤ x^(1/4:ℝ)) (by decide : (4:ℕ) ≠ 0)).mp
    rw [← Real.rpow_mul_natCast xp.le,
      show (1/4:ℝ)*(↑(4:ℕ):ℝ)=1 by norm_num,Real.rpow_one]
    linarith
  have u : 5000*x^(2*a) ≤ x^(2*(1/4:ℝ)) := by
    refine (mul_le_mul_of_nonneg_right m (by positivity)).trans ?_
    rw [← Real.rpow_add xp]
    exact Real.rpow_le_rpow_of_exponent_le x1 (by linarith)
  have l : 0 ≤ 1+Real.log x := by linarith [Real.log_nonneg x1]
  rw [div_le_iff₀ xp] at t ⊢
  linarith only [t,mul_le_mul_of_nonneg_right u l]

/-- Explicit lower strip at the split 3/8. -/
theorem alhLow {n : ℕ} (hn : 10^15 ≤ n) {a : ℝ} (lo : 1/2048 ≤ a) (hi : a ≤ 3/8) :
    ahCondition n a := by
  have h : (10:ℝ)^15 ≤ n := by exact_mod_cast hn
  unfold ahCondition ahPop
  rcases le_total a (1/8) with u|l
  · exact alhLowLift h hi (by norm_num : (0:ℝ) ≤ 1/50000000)
      (alhLowTiny h u) (alhLowSmall (by norm_num) lo hi (by norm_num))
  rcases le_total a (1/4) with u|b
  · refine alhLowLift h hi (by norm_num : (0:ℝ) ≤ 1/10^4)
      (alhLowError h 2 8 (3*10^7) (by decide) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) ?_)
      (alhLowSmall (by norm_num) l hi (by norm_num))
    push_cast
    linarith
  rcases le_total a (1/3) with u|v
  · refine alhLowLift h hi (by norm_num : (0:ℝ) ≤ 1/8)
      (alhLowError h 3 5 100000 (by decide) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) ?_)
      (alhLowMiddle b hi)
    push_cast
    linarith
  · refine alhLowLift h hi (by norm_num : (0:ℝ) ≤ 43/100)
      (alhLowError h 4 4 5600 (by decide) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) ?_)
      (alhLowLarge v hi)
    push_cast
    linarith

#print axioms alhLow
end Pairing.Work.Growth
