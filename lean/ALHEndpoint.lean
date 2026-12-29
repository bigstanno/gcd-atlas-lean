import ALHCoeffs
noncomputable section
namespace Pairing.Work.Growth
open Finset
set_option maxHeartbeats 2400000
variable {p q n : ℕ}

theorem alhSized (size : 10^15 ≤ n) (hB : ahB n (3/8) ≤ 12/5) :
    ((n:ℝ)^(3/8:ℝ))^6 * ajNull n (3/8) ≤ 190 * (n:ℝ)^2 := by
  have hn : 4 ≤ n := by omega
  have h := ajNullBound (a:=3/8) hn (by norm_num) (by norm_num)
  have b := ahBOne hn (by norm_num : (0:ℝ) < 3/8)
  have h1 := mul_le_mul_of_nonneg_right (alhA hn) (sq_nonneg (n:ℝ))
  have h2 := pow_le_pow_left₀ (show 0 ≤ (n:ℝ) * ahB n (3/8) by positivity)
    (mul_le_mul_of_nonneg_left hB (Nat.cast_nonneg n)) 2
  have h3 := mul_le_mul h1 h2 (sq_nonneg _) (by positivity)
  have t : (10:ℝ)^15 ≤ n := by exact_mod_cast size
  have v : (144/5) * (n:ℝ)^2 ≤ 190 * ((1-(3/8:ℝ))^4 * ahPop n) := by
    unfold ahPop
    nlinarith [mul_nonneg (Nat.cast_nonneg n) (show 0 ≤ (n:ℝ)-1000 by linarith)]
  have hp := ahPopPos hn
  apply le_of_mul_le_mul_right _ (show 0 < (1-(3/8:ℝ))^4 * ahPop n by positivity)
  linarith only [h,h3,mul_le_mul_of_nonneg_right v (sq_nonneg (n:ℝ))]

theorem alhThreeEighths (hp : p.Prime) (hq : q.Prime) (pg : 3 ≤ p) (le : p ≤ q)
    (size : 10^15 ≤ 2*(p*q)) :
    let n := 2*(p*q)
    2 * ajNull n (3/8) < (11/2)*((n:ℝ)-1)^(1-3*(3/8:ℝ)) := by
  intro n
  have t : (10:ℝ)^15 ≤ n := by exact_mod_cast size
  have np : 0 < (n:ℝ) := by linarith
  have z : (70:ℝ) < (n:ℝ)^(1/8:ℝ) := by
    apply (pow_lt_pow_iff_left₀ (by norm_num : (0:ℝ) ≤ 70)
      (by positivity : 0 ≤ (n:ℝ)^(1/8:ℝ)) (by decide : (8:ℕ) ≠ 0)).mp
    rw [← Real.rpow_mul_natCast np.le,show (1/8:ℝ)*(↑(8:ℕ):ℝ) = 1 by norm_num,
      Real.rpow_one]
    exact lt_of_lt_of_le (by norm_num) t
  have bound : ((n:ℝ)^(3/8:ℝ))^6 * ajNull n (3/8) ≤ 190 * (n:ℝ)^2 :=
    alhSized size (alhB hp hq pg le size)
  refine lt_of_lt_of_le ?_ (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_nonpos (by linarith : 0 < (n:ℝ)-1)
      (by linarith : (n:ℝ)-1 ≤ n) (by norm_num : 1-3*(3/8:ℝ) ≤ 0)) (by norm_num))
  have eq : ((n:ℝ)^(3/8:ℝ))^6 * (n:ℝ)^(1-3*(3/8:ℝ)) = (n:ℝ)^2 * (n:ℝ)^(1/8:ℝ) := by
    rw [← Real.rpow_mul_natCast np.le,← Real.rpow_add np,← Real.rpow_two (n:ℝ),
      ← Real.rpow_add np]
    norm_num
  apply lt_of_mul_lt_mul_left _ (by positivity : (0:ℝ) ≤ ((n:ℝ)^(3/8:ℝ))^6)
  linarith only [bound,eq,pow_pos np 2,mul_lt_mul_of_pos_left z (pow_pos np 2)]
#print axioms alhThreeEighths
end Pairing.Work.Growth
