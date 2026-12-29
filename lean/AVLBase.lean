import AVMBase
import AVLConv
noncomputable section
namespace Pairing.Work.Growth
open Finset
set_option maxHeartbeats 2000000
variable {q : ℕ} {a : ℝ}

/-- Uniform rate bound from the exact six-divisor sum and the prime q. -/
theorem avlRates (hq : q.Prime) (big : 1583 ≤ q) (ha : 0 < a) (hi : a ≤ 1/4) :
    (∑ d ∈ (6*q).divisors, anRate d a) ≤ 15/4 := by
  have h : Nat.Coprime 6 q := (hq.coprime_iff_not_dvd.mpr
    (fun d => (show 6 < q by omega).not_ge (Nat.le_of_dvd (by decide) d))).symm
  have t := avmSplit ha h (2*a)
  change (∑ e ∈ (6*q).divisors, anRate e a) = (∑ e ∈ (6:ℕ).divisors, anRate e a) *
    (∑ e ∈ q.divisors, anRate e a) at t
  have qh : ∑ e ∈ q.divisors, anRate e a ≤ 2 := by
    have rate (d : ℕ) (hd : 1 ≤ d) : anRate d a ≤ 1 := by
      rw [anRate,div_le_one (by positivity)]
      exact ahJLe hd ha
    rw [hq.divisors,sum_insert (by simp [hq.ne_one.symm]),sum_singleton]
    linarith only [rate 1 le_rfl,rate q hq.pos]
  have two : 7/10 ≤ 1/(2:ℝ)^(2*a) := by
    rw [le_div_iff₀ (by positivity)]
    refine le_trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le
      (by norm_num : (1:ℝ) ≤ 2) (show 2*a ≤ 1/2 by linarith)) (by norm_num)) ?_
    apply (pow_le_pow_iff_left₀ (by positivity) zero_le_one (by decide : (2:ℕ) ≠ 0)).mp
    rw [mul_pow,← Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2)]
    norm_num
  have three : 57/100 ≤ 1/(3:ℝ)^(2*a) := by
    rw [le_div_iff₀ (by positivity)]
    refine le_trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le
      (by norm_num : (1:ℝ) ≤ 3) (show 2*a ≤ 1/2 by linarith)) (by norm_num)) ?_
    apply (pow_le_pow_iff_left₀ (by positivity) zero_le_one (by decide : (2:ℕ) ≠ 0)).mp
    rw [mul_pow,← Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 3)]
    norm_num
  rw [t]
  have p : 0 ≤ ∑ e ∈ (6:ℕ).divisors, anRate e a :=
    sum_nonneg fun e he => div_nonneg (afJPos ha (Nat.pos_of_mem_divisors he)).le (by positivity)
  refine le_trans (mul_le_mul_of_nonneg_left qh p) ?_
  rw [avmR ha]
  have z := one_div_le_one_div_of_le zero_lt_one (Real.one_le_rpow
    (by norm_num : (1:ℝ) ≤ 3) (show 0 ≤ 2*a by positivity))
  linarith only [mul_le_mul (sub_le_sub_left two 2) (sub_le_sub_left three 2)
    (by linarith only [z]) (by norm_num)]

theorem avlBase (hq : q.Prime) (big : 1583 ≤ q) (lo : 1/5 ≤ a) :
    4/3 ≤ ahB (6*q) a := by
  have ha : 0 < a := by linarith
  have two : 13/10 ≤ (2:ℝ)^(2*a) := by
    refine le_trans ?_ (Real.rpow_le_rpow_of_exponent_le
      (by norm_num : (1:ℝ) ≤ 2) (show 2/5 ≤ 2*a by linarith))
    apply (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by decide : (5:ℕ) ≠ 0)).mp
    rw [← Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2)]
    norm_num
  have three : 3/2 ≤ (3:ℝ)^(2*a) := by
    refine le_trans ?_ (Real.rpow_le_rpow_of_exponent_le
      (by norm_num : (1:ℝ) ≤ 3) (show 2/5 ≤ 2*a by linarith))
    apply (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by decide : (5:ℕ) ≠ 0)).mp
    rw [← Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 3)]
    norm_num
  rw [avmB ha hq (by omega)]
  refine le_trans ?_ (le_mul_of_one_le_right (zero_le_one.trans (ahBOne (by decide : 4 ≤ 6) ha))
    (le_add_of_nonneg_right (div_nonneg (sub_nonneg.mpr (Real.one_le_rpow
      (by exact_mod_cast hq.pos) (by positivity))) (Nat.cast_nonneg q))))
  rw [avmSix ha]
  linarith only [mul_le_mul (add_le_add_right two (1:ℝ)) (add_le_add_right three (2:ℝ))
    (by norm_num) (by positivity)]

#print axioms avlRates
#print axioms avlBase
end Pairing.Work.Growth
