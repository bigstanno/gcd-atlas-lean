import AKMain
noncomputable section
namespace Pairing.Work.Growth
open Finset Board Equiv
set_option maxHeartbeats 1800000

private theorem alhEndpoint {n : ℕ} (hn : 4 ≤ n) (a : ℝ) :
    2 * ajNull n a < (11/2)*((n:ℝ)-1)^(1-3*a) ↔
      2 * zNull n (((n:ℝ)-1)^(-3:ℝ)) a < (11/2)*((n:ℝ)-1) := by
  have hm : 0 < (n:ℝ)-1 := by linarith [show (4:ℝ) ≤ n by exact_mod_cast hn]
  rw [ajScale hn,← mul_div_assoc,div_lt_iff₀ (by positivity),
    ← Real.rpow_mul hm.le, show 1-3*a=1+(-3)*a by ring,
    Real.rpow_add hm,Real.rpow_one,mul_assoc]

/-- Dividing the shuffled sum by m^(-3a) makes the target constant.
The rescaled sum is convex in a, so checking the endpoints suffices. -/
theorem alhInterpolate {n : ℕ} (hn : 4 ≤ n)
    (l : 2 * ajNull n (3/8) < (11/2)*((n:ℝ)-1)^(1-3*(3/8:ℝ)))
    (r : 2 * ajNull n (1/2) < (11/2)*((n:ℝ)-1)^(1-3*(1/2:ℝ)))
    {a : ℝ} (lo : 3/8 ≤ a) (hi : a ≤ 1/2) :
    2 * ajNull n a < (11/2)*((n:ℝ)-1)^(1-3*a) := by
  rcases hi.eq_or_lt with e|lt
  · exact e.symm ▸ r
  have hm : 0 < (n:ℝ)-1 := by linarith [show (4:ℝ) ≤ n by exact_mod_cast hn]
  rw [alhEndpoint hn] at l r ⊢
  have c : 0 < 4-8*a := by linarith
  have d : 0 ≤ 8*a-3 := by linarith
  have mix := (zConvex n (r:=((n:ℝ)-1)^(-3:ℝ)) (by positivity)).2
    (Set.mem_univ (3/8:ℝ)) (Set.mem_univ (1/2:ℝ)) c.le d (by ring)
  simp only [smul_eq_mul,show (4-8*a)*(3/8)+(8*a-3)*(1/2)=a by ring] at mix
  linarith only [mix,mul_lt_mul_of_pos_left l c,mul_le_mul_of_nonneg_left r.le d]

private theorem alhHalfLog {x : ℝ} (big : 10^14 ≤ x) :
    8*(2048*(1+Real.log x)) < x^(1/2:ℝ) := by
  have px : 0 < x := lt_of_lt_of_le (by norm_num) big
  have h : 10^7 ≤ x^(1/2:ℝ) := by
    rw [← Real.sqrt_eq_rpow]
    exact Real.le_sqrt_of_sq_le (le_trans (by norm_num : ((10:ℝ)^7)^2 ≤ 10^14) big)
  have t := Real.log_le_sub_one_of_pos (by positivity : 0 < x^(1/2:ℝ)/10^7)
  rw [Real.log_div (by positivity) (by positivity),Real.log_rpow px,Real.log_pow] at t
  push_cast at t
  linarith only [h,t,Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 10)]

private theorem alhHalfReal {x : ℝ} (big : 10^14 ≤ x) :
    2 * (x^2*(2048*(1+Real.log x)/x^3)^(2*(1/2:ℝ))) <
      (11/2)*x^(1-3*(1/2:ℝ)) := by
  have px : 0 < x := lt_of_lt_of_le (by norm_num) big
  rw [show 2*(1/2:ℝ)=1 by norm_num, Real.rpow_one,
    show 1-3*(1/2:ℝ)=(1/2:ℝ)-1 by norm_num, Real.rpow_sub px,Real.rpow_one]
  field_simp
  linarith only [alhHalfLog big, Real.rpow_pos_of_pos px (1/2:ℝ)]

theorem alhHalf {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (pg : 3 ≤ p)
    (size : 10^15 ≤ 2*(p*q)) :
    2 * ajNull (2*(p*q)) (1/2) <
      (11/2)*((↑(2*(p*q):ℕ):ℝ)-1)^(1-3*(1/2:ℝ)) := by
  have big : 10^14 ≤ (↑(2*(p*q)-1:ℕ):ℝ) := by
    exact_mod_cast (show 10^14 ≤ 2*(p*q)-1 by omega)
  rw [← Nat.cast_one (R:=ℝ),← Nat.cast_sub (show 1 ≤ 2*(p*q) by omega),Nat.cast_one]
  exact (mul_le_mul_of_nonneg_left (ahHighNull hp hq pg (by norm_num : (0:ℝ) < 1/2) le_rfl)
    (by norm_num : (0:ℝ) ≤ 2)).trans_lt (alhHalfReal big)

#print axioms alhHalf
#print axioms alhInterpolate
end Pairing.Work.Growth
