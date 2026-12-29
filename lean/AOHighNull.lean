import AOHighConvex
import AOHighScalar
noncomputable section
namespace Pairing.Work.Growth
open Finset
set_option maxHeartbeats 2300000
variable {n p q : ℕ} {a : ℝ}

theorem aoNullUpper (hn : 4 ≤ n) (ha : 0 < a) (hi : a ≤ 1/2) :
    ((n:ℝ)^a)^2 * (1-a)^4 * ahPop n * aoNull n a ≤
      (n:ℝ)^4 * (ahB n a)^2 * aoHighA n a := by
  have x : (1-a)^2 * ((n:ℝ)^a)^2 * (∑ d ∈ Icc 1 (n-1), anX ((n-1)/d) a) ≤
      (n:ℝ)^2 * aoHighA n a := by
    rw [aoHighA,mul_sum,mul_sum]
    refine sum_le_sum fun d hd => ?_
    have dp : 0 < d := (mem_Icc.mp hd).1
    rw [mul_assoc,aoScaledX dp n a,← mul_div_assoc,le_div_iff₀ (by positivity)]
    linarith only [mul_le_mul_of_nonneg_left (aoXTop hn dp ha hi)
      (show 0 ≤ (d:ℝ)^(2*a) by positivity)]
  have v : (1-a)^2 * ahPop n * ahV n a ≤ ((n:ℝ)*ahB n a)^2 := by
    rw [ahV,mul_assoc,mul_div_cancel₀ _ (ahPopPos hn).ne']
    exact aoVTop hn ha hi
  rw [aoNull]
  linarith only [mul_le_mul x v
    (mul_nonneg (mul_nonneg (sq_nonneg _) (ahPopPos hn).le) (ahVPos hn a))
    (mul_nonneg (sq_nonneg _) (show 0 ≤ aoHighA n a from sum_nonneg fun _ _ => by positivity))]

private theorem aoNullEndpoint (size : 10^10 ≤ n) (ha : 0 < a) (hi : a ≤ 1/2)
    (bound : 2*(ahB n a)^2*aoHighA n a <
      9*(999/1000)*(1-a)^4*(n:ℝ)^(3*a-1)) :
    2*aoNull n a < 9*(n:ℝ)*(n:ℝ)^a := by
  have big : (10:ℝ)^10 ≤ n := by exact_mod_cast size
  have np : (0:ℝ) < n := by linarith
  have hn : 4 ≤ n := by omega
  have pop : 999/1000 * (n:ℝ)^2 ≤ ahPop n := by
    unfold ahPop
    nlinarith [mul_nonneg np.le (show 0 ≤ (n:ℝ)-3000 by linarith)]
  have eq : (n:ℝ)^2 * (n:ℝ)^(3*a-1) = (n:ℝ) * ((n:ℝ)^a)^3 := by
    rw [show 3*a-1 = a*↑(3:ℕ)-1 by push_cast; ring,Real.rpow_sub np,
      Real.rpow_one,Real.rpow_mul_natCast np.le]
    field_simp
  have prod := mul_le_mul_of_nonneg_left pop (show
    0 ≤ 9*(1-a)^4*((n:ℝ)^2*(n:ℝ)^(3*a-1)) by positivity)
  have upper := aoNullUpper hn ha hi
  apply lt_of_mul_lt_mul_left _
    (show 0 ≤ ((n:ℝ)^a)^2 * (1-a)^4 * ahPop n from
      mul_nonneg (by positivity) (ahPopPos hn).le)
  calc
    _ ≤ 2*((n:ℝ)^4 * (ahB n a)^2 * aoHighA n a) := by linarith only [upper]
    _ < 9*(1-a)^4*((n:ℝ)^2*(n:ℝ)^(3*a-1))*(999/1000*(n:ℝ)^2) := by
      linarith only [mul_lt_mul_of_pos_left bound (pow_pos np 4)]
    _ ≤ _ := prod.trans_eq (by rw [eq]; ring)

/-- The full count-only null estimate, including both endpoints. -/
theorem aoHighNull (hp : p.Prime) (hq : q.Prime) (pg : 3 ≤ p) (le : p ≤ q)
    (size : 10^10 ≤ 2*(p*q)) (lo : 2/5 ≤ a) (hi : a ≤ 1/2) :
    2*aoNull (2*(p*q)) a < 9*(↑(2*(p*q):ℕ):ℝ)*((↑(2*(p*q):ℕ):ℝ)^a) := by
  exact aoInterpolate (by omega)
    (aoNullEndpoint size (by norm_num) (by norm_num) (aoHighLeft hp hq pg le size))
    (aoNullEndpoint size (by norm_num) le_rfl (aoHighRight size (ahCount hp hq))) lo hi

#print axioms aoNullUpper
#print axioms aoHighNull
end Pairing.Work.Growth
