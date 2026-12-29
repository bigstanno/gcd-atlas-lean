import ASMFirst
noncomputable section
namespace Pairing.Work.Growth
set_option maxHeartbeats 2300000
variable {a x : ℝ}

/-- One tangent will be used at n and one at the tail cutoff. -/
theorem asmPower {z N : ℝ} {m : ℕ} (xp : 0 ≤ x) (xa : x = 4/5-2*a)
    (large : (3:ℝ)^m ≤ N) (zp : 0 ≤ z) (zk : z^5 ≤ N) :
    z*(1+(m:ℝ)*x) ≤ N^(1-2*a) := by
  have no : 1 ≤ N := (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 3)).trans large
  have np := zero_lt_one.trans_le no
  have l : (m:ℝ) ≤ Real.log N := by
    rw [Real.le_log_iff_exp_le np]
    have h := pow_le_pow_left₀ (Real.exp_pos 1).le Real.exp_one_lt_three.le m
    rw [← Real.exp_natCast_mul,mul_one] at h
    exact h.trans large
  have t : 1+(m:ℝ)*x ≤ N^x := by
    rw [Real.rpow_def_of_pos np]
    refine le_trans ?_ (Real.add_one_le_exp _)
    linarith only [mul_le_mul_of_nonneg_right l xp]
  have start : z ≤ N^(1-2*a-x) := amRoot no zp 1 5 (by decide)
    (by rw [pow_one]; exact zk) (by push_cast; linarith only [xa])
  refine le_trans (mul_le_mul start t (by positivity) (by positivity)) ?_
  rw [← Real.rpow_add np,sub_add_cancel]

theorem asmRate (hi : a ≤ 2/5) : (1-426/1000)*(2:ℝ)^(2*a) ≤ 1 := by
  refine le_trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le
    (by norm_num : (1:ℝ) ≤ 2) (show 2*a ≤ 4/5 by linarith)) (by norm_num :
      (0:ℝ) ≤ 1-426/1000)) ?_
  apply (pow_le_pow_iff_left₀ (by positivity :
    (0:ℝ) ≤ (1-426/1000)*(2:ℝ)^(4/5:ℝ)) zero_le_one (by decide : (5:ℕ) ≠ 0)).mp
  rw [mul_pow,← Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2)]
  norm_num

theorem asmBase (ap : 0 < a) (xp : 0 ≤ x) (xu : x ≤ 1/20) (xa : x = 4/5-2*a) :
    137/100-(609/1000)*x ≤ ahB 2 a := by
  have h : 174/100 ≤ (2:ℝ)^(2*a+x) := by
    rw [show 2*a+x = 4/5 by linarith only [xa]]
    apply (pow_le_pow_iff_left₀ (by norm_num : (0:ℝ) ≤ 174/100)
      (by positivity : 0 ≤ (2:ℝ)^(4/5:ℝ)) (by decide : (5:ℕ) ≠ 0)).mp
    rw [← Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2)]
    norm_num
  linarith only [asdBase ap xp (by linarith only [xu]) h]

theorem asmRowMargin (xp : 0 ≤ x) (xu : x ≤ 1/20) (xa : x = 4/5-2*a) :
    (1+3*(846/1000+x))*(1+426/1000)+(1-2*a) ≤
      (1-(846/1000+x))*(137/100-(609/1000)*x)*(25*(1+14*x)) := by
  linarith only [xp,xa,mul_le_mul_of_nonneg_left xu xp,pow_nonneg xp 3]

/-- After multiplying through by t, the tail power and (1+t)^4,
the difference has strictly positive coefficients in x. -/
theorem asmMargin (xp : 0 ≤ x) (xa : x = 4/5-2*a) :
    (1+1/((1-2*a)*(38/10*(1+6*x))))*asdWeight a^2 < (846/1000+x)^2 := by
  have ht : 1-2*a = 1/5+x := by linarith only [xa]
  have hw : asdWeight a = (4002004/1000000)*(1/5+x)/(6/5+x)^2 := by
    rw [asdWeight,ht,show 1-a = (6/5+x)/2 by linarith only [xa]]
    field_simp
    ring
  rw [hw,ht]
  field_simp
  linarith only [xp,pow_nonneg xp 2,pow_nonneg xp 3,pow_nonneg xp 4,pow_nonneg xp 5,
    pow_nonneg xp 6,pow_nonneg xp 7,pow_nonneg xp 8]

#print axioms asmPower
#print axioms asmRate
#print axioms asmBase
#print axioms asmRowMargin
#print axioms asmMargin
end Pairing.Work.Growth
