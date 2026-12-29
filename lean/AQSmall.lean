import AQEarly
noncomputable section
namespace Pairing.Work.Growth
open Finset
set_option maxHeartbeats 2900000

/-- Tangency of log at x^(1/r)=10^k gives a uniform error bound once
M^r ≤ 10^8. Each exponent interval uses a separate integer certificate. -/
private theorem aqEarlyError {x a e : ℝ} (hx : 10^8 ≤ x) (r k : ℕ) (M : ℝ)
    (hr : 0 < r) (hp : 0 ≤ M) (hm : M^r ≤ 10^8)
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
    have l := mul_le_mul_of_nonneg_left apEarlyLogTen (show 0 ≤ (r:ℝ)*k by positivity)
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

/-- A single quarter-exponent bound, scaled down by a certified
128th-power comparison on each of the earlier intervals. -/
private theorem aqEarlyScale {x a c e : ℝ} (hx : 10^8 ≤ x) (j : ℕ)
    (cp : 0 < c) (hm : c^128 ≤ ((10:ℝ)^8)^j)
    (ha : (j:ℝ)/128 + 2*a ≤ 1/2) (ce : c*e = 63/500) :
    64*x^(2*a)*(1+Real.log x)/x ≤ e := by
  have xp : 0 < x := by linarith
  have x1 : 1 ≤ x := by linarith
  have t : 64*x^(2*(1/4:ℝ))*(1+Real.log x)/x ≤ 63/500 :=
    aqEarlyError hx 2 4 10000 (by decide) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have m : c ≤ x^((j:ℝ)/128) := by
    apply (pow_le_pow_iff_left₀ cp.le (by positivity : 0 ≤ x^((j:ℝ)/128))
      (by decide : (128:ℕ) ≠ 0)).mp
    rw [← Real.rpow_mul_natCast xp.le, show (j:ℝ)/128 * (↑(128:ℕ):ℝ) = j by
      push_cast; ring,Real.rpow_natCast]
    exact hm.trans (pow_le_pow_left₀ (by positivity) hx j)
  have u : c*x^(2*a) ≤ x^(2*(1/4:ℝ)) := by
    refine (mul_le_mul_of_nonneg_right m (by positivity)).trans ?_
    rw [← Real.rpow_add xp]
    exact Real.rpow_le_rpow_of_exponent_le x1 (by linarith)
  have l : 0 ≤ 1+Real.log x := by linarith [Real.log_nonneg x1]
  apply le_of_mul_le_mul_left _ cp
  rw [ce,← mul_div_assoc,div_le_iff₀ xp]
  rw [div_le_iff₀ xp] at t
  linarith only [t,mul_le_mul_of_nonneg_right u l]

/-- The small exponent condition holds already at n ≥ 10^8. -/
theorem aqEarly {n : ℕ} (hn : 10^8 ≤ n) {a : ℝ} (lo : 1/128 ≤ a) (hi : a ≤ 1/4) :
    ahCondition n a := by
  have h : (10:ℝ)^8 ≤ n := by exact_mod_cast hn
  unfold ahCondition ahPop
  rcases le_total a (1/32) with t|l1
  · refine aqEarlyLift h hi (by norm_num : (0:ℝ) ≤ 63/(500*3000))
      (aqEarlyScale h 56 (by norm_num : (0:ℝ) < 3000) (by norm_num) ?_ (by norm_num))
      (aqEarlyGap (by norm_num) lo hi (by norm_num) (by norm_num))
    push_cast
    linarith
  rcases le_total a (1/10) with t|l2
  · refine aqEarlyLift h hi (by norm_num : (0:ℝ) ≤ 63/(500*220))
      (aqEarlyScale h 38 (by norm_num : (0:ℝ) < 220) (by norm_num) ?_ (by norm_num))
      (aqEarlyGap (by norm_num) l1 hi (by norm_num) (by norm_num))
    push_cast
    linarith
  rcases le_total a (1/6) with t|l3
  · refine aqEarlyLift h hi (by norm_num : (0:ℝ) ≤ 63/(500*20))
      (aqEarlyScale h 21 (by norm_num : (0:ℝ) < 20) (by norm_num) ?_ (by norm_num))
      (aqEarlyGap (by norm_num) l2 hi (by norm_num) (by norm_num))
    push_cast
    linarith
  rcases le_total a (1/5) with t|l4
  · refine aqEarlyLift h hi (by norm_num : (0:ℝ) ≤ 63/(500*5))
      (aqEarlyScale h 12 (by norm_num : (0:ℝ) < 5) (by norm_num) ?_ (by norm_num))
      (aqEarlyGap (by norm_num) l3 hi (by norm_num) (by norm_num))
    push_cast
    linarith
  rcases le_total a (9/40) with t|l5
  · refine aqEarlyLift h hi (by norm_num : (0:ℝ) ≤ 63/(500*2))
      (aqEarlyScale h 6 (by norm_num : (0:ℝ) < 2) (by norm_num) ?_ (by norm_num))
      (aqEarlyGap (by norm_num) l4 hi (by norm_num) (by norm_num))
    push_cast
    linarith
  · refine aqEarlyLift h hi (by norm_num : (0:ℝ) ≤ 63/(500*1))
      (aqEarlyScale h 0 (by norm_num : (0:ℝ) < 1) (by norm_num) ?_ (by norm_num))
      (aqEarlyGap (by norm_num) l5 hi (by norm_num) (by norm_num))
    push_cast
    linarith

theorem aqLow {n : ℕ} {a : ℝ} {K : Finset ℕ}
    (size : 10^8 ≤ n) (card : n.divisors.card ≤ 8)
    (lo : 1/128 ≤ a) (hi : a ≤ 1/4) (ks : K ⊆ Icc 1 (n-1)) (one : 1 ∈ K) :
    aoWins n a K :=
  aoWinsOfCondition (by omega) card (by linarith) (by linarith) (aqEarly size lo hi) ks one

#print axioms aqEarly
#print axioms aqLow
end Pairing.Work.Growth
