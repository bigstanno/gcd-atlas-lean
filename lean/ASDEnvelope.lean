import ASDGain
noncomputable section
namespace Pairing.Work.Growth
open Finset
set_option maxHeartbeats 2000000
variable {a : ℝ}

/-- The lower tangent to the exponential at the right endpoint of the band. -/
theorem asdBase {x y : ℝ} (ap : 0 < a) (xp : 0 ≤ x) (xu : x ≤ 1/4)
    (yl : y ≤ (2:ℝ)^(2*a+x)) :
    (1+y*(1-(7/10)*x))/2 ≤ ahB 2 a := by
  have lower : y*(1-(7/10)*x) ≤ (2:ℝ)^(2*a) := by
    have t : 1-(7/10)*x ≤ (2:ℝ)^(-x) := by
      rw [Real.rpow_def_of_pos (by norm_num : (0:ℝ) < 2)]
      refine le_trans ?_ (Real.add_one_le_exp _)
      linarith only [xp,mul_le_mul_of_nonneg_right Real.log_two_lt_d9.le xp]
    refine le_trans (mul_le_mul yl t (by linarith only [xu]) (by positivity)) ?_
    rw [← Real.rpow_add (by norm_num : (0:ℝ) < 2),add_neg_cancel_right]
  have one : afJ a 1 = 1 := by simpa using afJSum ap (by decide : 0 < 1)
  have h := afJSum ap Nat.prime_two.pos
  unfold ahB
  rw [Nat.Prime.divisors Nat.prime_two,sum_insert (by decide),sum_singleton,one] at h ⊢
  push_cast at h ⊢
  linarith only [h,lower]

/-- Since log N ≥ 8, the fourth power of a tangent gives a polynomial
lower estimate for N raised to the exponent offset x. -/
theorem asdPower {x z N : ℝ} (large : 6561 ≤ N) (xp : 0 ≤ x)
    (start : z ≤ N^(1-2*a-x)) :
    z*(1+2*x)^4 ≤ N^(1-2*a) := by
  have np : 0 < N := by linarith
  have l : 8 ≤ Real.log N := by
    rw [Real.le_log_iff_exp_le np]
    have h := pow_le_pow_left₀ (Real.exp_pos 1).le Real.exp_one_lt_three.le 8
    rw [← Real.exp_natCast_mul] at h
    norm_num at h
    exact h.trans large
  have t : 1+2*x ≤ Real.exp (Real.log N*x/4) := by
    refine le_trans ?_ (Real.add_one_le_exp _)
    linarith only [mul_le_mul_of_nonneg_right l xp]
  have h : (1+2*x)^4 ≤ N^x := by
    refine le_trans (pow_le_pow_left₀ (by positivity) t 4) ?_
    rw [← Real.exp_natCast_mul,Real.rpow_def_of_pos np]
    push_cast
    exact le_of_eq (congrArg Real.exp (by ring))
  refine le_trans (mul_le_mul start h (by positivity) (by positivity)) ?_
  rw [← Real.rpow_add np,sub_add_cancel]

theorem asdWeightLe (lo : 1/4 ≤ a) (hi : 2*a < 1) : asdWeight a ≤ 1 := by
  have ua : 0 < 1-a := by linarith
  rw [asdWeight,← mul_div_assoc,div_le_one (by positivity)]
  nlinarith only [lo,sq_nonneg (a-1/4)]

#print axioms asdBase
#print axioms asdPower
#print axioms asdWeightLe
end Pairing.Work.Growth
