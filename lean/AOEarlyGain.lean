import AOEarly
import AOThinRows
noncomputable section
namespace Pairing.Work.Growth
open Finset
set_option maxHeartbeats 2200000
variable {n d : ℕ} {a : ℝ}

/-- The same leading term and error as in ahYLo hold for the smaller line. -/
theorem aoEarlySquare (hn : 4 ≤ n) (hd : 1 ≤ d) (card : n.divisors.card ≤ 8)
    (ha : 0 < a) (au : 2*a < 1) :
    ((n:ℝ)*ahB n a)^2 - ahErr n a * (d:ℝ)^(1-2*a) ≤
      (d:ℝ)^2 * (1-2*a)^2 * ahQ n (aoThin n d a) := by
  let b := (n:ℝ)*ahB n a
  let t := 16*(n:ℝ)^(2*a)*(d:ℝ)^(1-2*a)
  have bp : 0 ≤ b := mul_nonneg (Nat.cast_nonneg _) (zero_le_one.trans (ahBOne hn ha))
  have rates : (∑ e ∈ n.divisors, anRate e a) ≤ 8 := by
    refine le_trans (sum_le_sum (g:=fun _ => (1:ℝ)) (fun e he => ?_)) ?_
    · have ep := Nat.pos_of_mem_divisors he
      rw [anRate,div_le_one (by positivity)]
      exact ahJLe ep ha
    rw [sum_const,nsmul_eq_mul,mul_one]
    exact_mod_cast card
  have fee : anFee n d a ≤ t :=
    mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (by linarith only [rates,ha] :
        (∑ e ∈ n.divisors, anRate e a)+(1-2*a) ≤ 16) (by positivity)) (by positivity)
  have rows (j : ℕ) : b - t ≤ (d:ℝ)*(1-2*a) *
      (∑ i ∈ range (n-1), if i=j then (0:ℝ) else aoThin n d a i) :=
    (sub_le_sub_left fee _).trans (aoThinRowsOf hn hd ha au j)
  rw [← mul_pow]
  refine le_trans ?_ (anSquared (aoThinNonneg n d a)
    (mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr au.le)) rows)
  have sub : b^2-2*b*t ≤ (max (b-t) 0)^2 := by
    rcases le_total 0 (b-t) with h|h
    · rw [max_eq_left h]
      nlinarith only [sq_nonneg t]
    · rw [max_eq_right h]
      nlinarith only [mul_nonpos_of_nonneg_of_nonpos bp h,sq_nonneg b]
  refine le_trans (le_of_eq ?_) sub
  unfold b t ahErr
  ring

/-- After normalization, a negative count-only gain costs at most a harmonic term. -/
theorem aoEarlyGain (hn : 4 ≤ n) (hd : 1 ≤ d) (card : n.divisors.card ≤ 8)
    (ha : 0 < a) (au : 2*a < 1) (lead : 0 ≤ ahLead n a) :
    (1-2*a)^2 * (n:ℝ)^(2*a) * max (-anGain n ((n-1)/d) 1 d a) 0 ≤
      ahErr n a / (d:ℝ) := by
  have dp : 0 < (d:ℝ) := by exact_mod_cast hd
  have ua : 0 < 1-a := by linarith
  have x : (d:ℝ)^2 * ahQ n (ahX n d a) ≤ (n:ℝ)^2 / (1-a)^2 := by
    rw [le_div_iff₀ (by positivity)]
    linarith only [ahXHi hn hd ha au]
  have y := aoEarlySquare hn hd card ha au
  have u := mul_le_mul_of_nonneg_left x (mul_nonneg (sq_nonneg (1-2*a)) (ahVPos hn a))
  have z : (d:ℝ)^2 * (1-2*a)^2 *
      (anScale n d a * -anGain n ((n-1)/d) 1 d a) ≤ ahErr n a * (d:ℝ)^(1-2*a) := by
    rw [mul_neg,aoThinGain hd]
    unfold ahLead at lead
    linarith only [y,u,lead]
  rcases le_total 0 (-anGain n ((n-1)/d) 1 d a) with h|h
  · rw [max_eq_left h]
    apply le_of_mul_le_mul_right _ (by positivity : 0 < (d:ℝ)*(d:ℝ)^(1-2*a))
    rw [anScale,Real.div_rpow (by positivity) dp.le,Real.rpow_sub dp,Real.rpow_one] at z
    rw [Real.rpow_sub dp,Real.rpow_one]
    convert z using 1 <;> field_simp
  · rw [max_eq_right h,mul_zero]
    exact div_nonneg (ahErrPos hn ha) dp.le

#print axioms aoEarlySquare
#print axioms aoEarlyGain
end Pairing.Work.Growth
