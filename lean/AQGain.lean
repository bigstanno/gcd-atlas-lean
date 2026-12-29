import AOEarlyGain
noncomputable section
namespace Pairing.Work.Growth
open Finset
set_option maxHeartbeats 2000000
variable {n d : ℕ} {a b : ℝ}

/-- Twice the row error coefficient, retaining the actual bound on the Jordan rates. -/
def aqErr (n : ℕ) (a b : ℝ) :=
  (2*b)*((n:ℝ)*ahB n a)*(n:ℝ)^(2*a)

private theorem aqSquare (hn : 4 ≤ n) (hd : 1 ≤ d) (ha : 0 < a) (au : 2*a < 1)
    (rates : (∑ e ∈ n.divisors, anRate e a)+(1-2*a) ≤ b) (bp : 0 ≤ b) :
    ((n:ℝ)*ahB n a)^2 - aqErr n a b * (d:ℝ)^(1-2*a) ≤
      (d:ℝ)^2 * (1-2*a)^2 * ahQ n (aoThin n d a) := by
  let v := (n:ℝ)*ahB n a
  let t := b*(n:ℝ)^(2*a)*(d:ℝ)^(1-2*a)
  have vp : 0 ≤ v := mul_nonneg (Nat.cast_nonneg _) (zero_le_one.trans (ahBOne hn ha))
  have tp : 0 ≤ t := by unfold t; positivity
  have fee : anFee n d a ≤ t :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right rates (by positivity)) (by positivity)
  have rows (j : ℕ) : v - t ≤ (d:ℝ)*(1-2*a) *
      (∑ i ∈ range (n-1), if i=j then (0:ℝ) else aoThin n d a i) :=
    (sub_le_sub_left fee _).trans (aoThinRowsOf hn hd ha au j)
  rw [← mul_pow]
  refine le_trans ?_ (anSquared (aoThinNonneg n d a)
    (mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr au.le)) rows)
  have sub : v^2-2*v*t ≤ (max (v-t) 0)^2 := by
    rcases le_total 0 (v-t) with h|h
    · rw [max_eq_left h]
      nlinarith only [sq_nonneg t]
    · rw [max_eq_right h]
      linarith only [mul_nonpos_of_nonneg_of_nonpos vp h,mul_nonneg vp tp]
  refine le_trans (le_of_eq ?_) sub
  unfold v t aqErr
  ring

/-- Keep the signed leading term until the loss estimate needs its sign. -/
private theorem aqFloor (hn : 4 ≤ n) (hd : 1 ≤ d) (ha : 0 < a) (au : 2*a < 1)
    (rates : (∑ e ∈ n.divisors, anRate e a)+(1-2*a) ≤ b) (bp : 0 ≤ b) :
    ahLead n a - aqErr n a b * (d:ℝ)^(1-2*a) ≤
      (d:ℝ)^2 * (1-2*a)^2 * (ahQ n (aoThin n d a) - ahV n a * ahQ n (ahX n d a)) := by
  have ua : 0 < 1-a := by linarith
  have x : (d:ℝ)^2 * ahQ n (ahX n d a) ≤ (n:ℝ)^2 / (1-a)^2 := by
    rw [le_div_iff₀ (by positivity)]
    linarith only [ahXHi hn hd ha au]
  have u := mul_le_mul_of_nonneg_left x (mul_nonneg (sq_nonneg (1-2*a)) (ahVPos hn a))
  unfold ahLead
  linarith only [aqSquare hn hd ha au rates bp,u]

theorem aqGain (hn : 4 ≤ n) (hd : 1 ≤ d) (ha : 0 < a) (au : 2*a < 1)
    (rates : (∑ e ∈ n.divisors, anRate e a)+(1-2*a) ≤ b) (bp : 0 ≤ b)
    (lead : 0 ≤ ahLead n a) :
    (1-2*a)^2 * (n:ℝ)^(2*a) * max (-anGain n ((n-1)/d) 1 d a) 0 ≤
      aqErr n a b / (d:ℝ) := by
  have dp : 0 < (d:ℝ) := by exact_mod_cast hd
  have z : (d:ℝ)^2 * (1-2*a)^2 *
      (anScale n d a * -anGain n ((n-1)/d) 1 d a) ≤ aqErr n a b * (d:ℝ)^(1-2*a) := by
    rw [mul_neg,aoThinGain hd]
    linarith only [aqFloor hn hd ha au rates bp,lead]
  rcases le_total 0 (-anGain n ((n-1)/d) 1 d a) with h|h
  · rw [max_eq_left h]
    apply le_of_mul_le_mul_right _ (by positivity : 0 < (d:ℝ)*(d:ℝ)^(1-2*a))
    rw [anScale,Real.div_rpow (by positivity) dp.le,Real.rpow_sub dp,Real.rpow_one] at z
    rw [Real.rpow_sub dp,Real.rpow_one]
    convert z using 1 <;> field_simp
  · rw [max_eq_right h,mul_zero]
    have v := ahBOne hn ha
    unfold aqErr
    positivity

/-- For d=1 the line used in the count bound is the original line. -/
theorem aqFirst (hn : 4 ≤ n) (ha : 0 < a) (au : 2*a < 1)
    (rates : (∑ e ∈ n.divisors, anRate e a)+(1-2*a) ≤ b) (bp : 0 ≤ b) :
    ahLead n a - aqErr n a b ≤ ahMult n a * afPart (n-1) a 1 := by
  have eq : aoThin n 1 a = ahL n 1 a (2*a) := by
    funext i
    simp [aoThin,ahL]
  have one : afJ a 1 = 1 := by simpa using afJSum ha (show 0<1 by decide)
  have h := aqFloor hn (show 1 ≤ 1 by decide) ha au rates bp
  rw [eq,Nat.cast_one,one_pow,one_mul,Real.one_rpow,mul_one] at h
  rw [ahMult,mul_assoc,ahScale hn,one,one_mul]
  exact h

#print axioms aqGain
#print axioms aqFirst
end Pairing.Work.Growth
