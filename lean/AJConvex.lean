import AJConvexBase
noncomputable section
namespace Pairing.Work.Growth
open Finset Board Equiv
set_option maxHeartbeats 1800000

/-- Relate the two averaging conventions before interpolating. -/
theorem ajScale {n : ℕ} (hn : 4 ≤ n) (v a : ℝ) :
    zNull n v a = ajNull n a / v^a := by
  have hm : 2 ≤ n-1 := by omega
  unfold zNull nShuffle
  rw [← sum_div,div_right_comm _ (v^a),Study03.uniform hm]
  unfold ajNull
  dsimp only
  unfold aeW
  rw [aeAs,aeSum (m:=n-1) (fun i j => Arrival.kernel a i j)]
  simp only [aeV,div_eq_mul_inv,mul_inv]
  ring

private theorem ajEndpoint {n : ℕ} (hn : 4 ≤ n) (a : ℝ) :
    2 * ajNull n a < (1/4)*((n:ℝ)-1)^(1-3*a) ↔
      2 * zNull n (((n:ℝ)-1)^(-3:ℝ)) a < (1/4)*((n:ℝ)-1) := by
  have hm : 0 < (n:ℝ)-1 := by linarith [show (4:ℝ) ≤ n by exact_mod_cast hn]
  rw [ajScale hn,← mul_div_assoc,div_lt_iff₀ (by positivity),
    ← Real.rpow_mul hm.le, show 1-3*a=1+(-3)*a by ring,
    Real.rpow_add hm,Real.rpow_one,mul_assoc]

/-- Dividing the shuffled sum by m^(-3a) makes the target constant.
The rescaled sum is convex in a, so checking the endpoints suffices. -/
theorem ajInterpolate {n : ℕ} (hn : 4 ≤ n)
    (l : 2 * ajNull n (2/5) < (1/4)*((n:ℝ)-1)^(1-3*(2/5:ℝ)))
    (r : 2 * ajNull n (1/2) < (1/4)*((n:ℝ)-1)^(1-3*(1/2:ℝ)))
    {a : ℝ} (lo : 2/5 ≤ a) (hi : a ≤ 1/2) :
    2 * ajNull n a < (1/4)*((n:ℝ)-1)^(1-3*a) := by
  rcases hi.eq_or_lt with e|lt
  · exact e.symm ▸ r
  have hm : 0 < (n:ℝ)-1 := by linarith [show (4:ℝ) ≤ n by exact_mod_cast hn]
  rw [ajEndpoint hn] at l r ⊢
  have c : 0 < 5-10*a := by linarith
  have d : 0 ≤ 10*a-4 := by linarith
  have mix := (zConvex n (r:=((n:ℝ)-1)^(-3:ℝ)) (by positivity)).2
    (Set.mem_univ (2/5:ℝ)) (Set.mem_univ (1/2:ℝ)) c.le d (by ring)
  simp only [smul_eq_mul,show (5-10*a)*(2/5)+(10*a-4)*(1/2)=a by ring] at mix
  linarith only [mix,mul_lt_mul_of_pos_left l c,mul_le_mul_of_nonneg_left r.le d]

private theorem ajHalfLog {x : ℝ} (big : 10^18 ≤ x) :
    8*(2048*(1+Real.log x)) < x^(1/2:ℝ) := by
  have px : 0 < x := lt_of_lt_of_le (by norm_num) big
  have h : 10^9 ≤ x^(1/2:ℝ) := by
    rw [← Real.sqrt_eq_rpow]
    exact Real.le_sqrt_of_sq_le (le_trans (by norm_num : ((10:ℝ)^9)^2 ≤ 10^18) big)
  have t := Real.log_le_sub_one_of_pos (by positivity : 0 < x^(1/2:ℝ)/10^9)
  rw [Real.log_div (by positivity) (by positivity),Real.log_rpow px,Real.log_pow] at t
  push_cast at t
  linarith only [h,t,Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 10)]

private theorem ajHalfReal {x : ℝ} (big : 10^18 ≤ x) :
    2 * (x^2*(2048*(1+Real.log x)/x^3)^(2*(1/2:ℝ))) <
      (1/4)*x^(1-3*(1/2:ℝ)) := by
  have px : 0 < x := lt_of_lt_of_le (by norm_num) big
  rw [show 2*(1/2:ℝ)=1 by norm_num, Real.rpow_one,
    show 1-3*(1/2:ℝ)=(1/2:ℝ)-1 by norm_num, Real.rpow_sub px,Real.rpow_one]
  field_simp
  linarith only [ajHalfLog big]

theorem ajHalf {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (pg : 3 ≤ p)
    (size : 10^19 ≤ 2*(p*q)) :
    2 * ajNull (2*(p*q)) (1/2) <
      (1/4)*((↑(2*(p*q):ℕ):ℝ)-1)^(1-3*(1/2:ℝ)) := by
  have big : 10^18 ≤ (↑(2*(p*q)-1:ℕ):ℝ) := by
    exact_mod_cast (show 10^18 ≤ 2*(p*q)-1 by omega)
  rw [← Nat.cast_one (R:=ℝ),← Nat.cast_sub (show 1 ≤ 2*(p*q) by omega),Nat.cast_one]
  exact (mul_le_mul_of_nonneg_left (ahHighNull hp hq pg (by norm_num : (0:ℝ) < 1/2) le_rfl)
    (by norm_num : (0:ℝ) ≤ 2)).trans_lt (ajHalfReal big)

#print axioms ajHalf
#print axioms ajScale
#print axioms ajInterpolate
end Pairing.Work.Growth
