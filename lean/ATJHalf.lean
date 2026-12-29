import ASHalf
noncomputable section
namespace Pairing.Work.Growth
open Board
set_option maxHeartbeats 2200000
variable {p : ℕ}

/-- Sharpen the logarithm tangent at 1582. The integer comparison
1582^11 ≤ 2^117 controls the tangent's constant term. -/
theorem atjHalfRange {m p q : ℕ} (pp : 3 ≤ p) (le : p ≤ q) (large : 1582 ≤ q)
    (em : m+1 = 2*(p*q)) :
    4 * (1 + Real.log m) * 12^2 * (2*(p:ℝ)) < 6 * ((m:ℝ)-1) := by
  have hg : (1582:ℝ) ≤ q := by exact_mod_cast large
  have pg : (3:ℝ) ≤ p := by exact_mod_cast pp
  have l : (p:ℝ) ≤ q := by exact_mod_cast le
  have eq : (m:ℝ)+1 = 2*((p:ℝ)*q) := by exact_mod_cast em
  have mq : 0 < m := by have := Nat.le_mul_of_pos_right p (by omega : 0 < q); omega
  have q0 : 0 < (q:ℝ) := by positivity
  have ml : Real.log m ≤ Real.log (2*((q:ℝ)*q)) :=
    Real.log_le_log (by positivity) (by linarith only [eq,mul_le_mul_of_nonneg_right l q0.le])
  rw [Real.log_mul (by norm_num) (by positivity),Real.log_mul q0.ne' q0.ne'] at ml
  have u := Real.log_le_sub_one_of_pos (show 0 < (q:ℝ)/1582 by positivity)
  rw [Real.log_div q0.ne' (by norm_num)] at u
  have lg := Real.log_le_log (by norm_num : (0:ℝ) < 1582^(11:ℕ))
    (by norm_num : (1582:ℝ)^(11:ℕ) ≤ 2^(117:ℕ))
  rw [Real.log_pow,Real.log_pow] at lg
  push_cast at lg
  have top : 1 + Real.log m ≤ (13/1250)*(q:ℝ) := by
    linarith only [u,ml,lg,Real.log_two_lt_d9,hg]
  linarith only [eq,mul_le_mul_of_nonneg_right top (show 0 ≤ (p:ℝ) by positivity),
    mul_le_mul pg hg (by norm_num) (by positivity)]

theorem atjHalfPair {q : ℕ} (hp : p.Prime) (hq : q.Prime) (pg : 3 ≤ p) (le : p ≤ q)
    (big : 1582 ≤ q) : ∃ v, ZShape (2*(p*q)) (1/2) v := by
  have pq := Nat.le_mul_of_pos_left q hp.pos
  have hn : 4 ≤ 2*(p*q) := by omega
  exact zPairFrom hp hq pg le (by norm_num) (asHalfStart hn hp.pos (zEdgeHalf (by omega))
    (asHalfLeg hp hq pg le) (atjHalfRange pg le big (by omega)))

#print axioms atjHalfRange
#print axioms atjHalfPair
end Pairing.Work.Growth
