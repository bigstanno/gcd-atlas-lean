import AJEdge
import AJCoeffs
noncomputable section
namespace Pairing.Work.Growth
open Finset
set_option maxHeartbeats 2400000
variable {p q n : ℕ}

theorem ajSized (size : 10^19 ≤ n) (hB : ahB n (2/5) ≤ 4) :
    ((n:ℝ)^(2/5:ℝ))^6 * ajNull n (2/5) ≤ 750 * (n:ℝ)^2 := by
  have hn : 4 ≤ n := by omega
  have h := ajNullBound (a:=2/5) hn (by norm_num) (by norm_num)
  have b := ahBOne hn (by norm_num : (0:ℝ) < 2/5)
  have h1 := mul_le_mul_of_nonneg_right (ajA hn) (sq_nonneg (n:ℝ))
  have h2 := pow_le_pow_left₀ (show 0 ≤ (n:ℝ) * ahB n (2/5) by positivity)
    (mul_le_mul_of_nonneg_left hB (Nat.cast_nonneg n)) 2
  have h3 := mul_le_mul h1 h2 (sq_nonneg _) (by positivity)
  have t : (10:ℝ)^19 ≤ n := by exact_mod_cast size
  have v : 96 * (n:ℝ)^2 ≤ 750 * ((1-(2/5:ℝ))^4 * ahPop n) := by
    unfold ahPop
    nlinarith [mul_nonneg (Nat.cast_nonneg n) (show 0 ≤ (n:ℝ)-1000 by linarith)]
  have hp := ahPopPos hn
  apply le_of_mul_le_mul_right _ (show 0 < (1-(2/5:ℝ))^4 * ahPop n by positivity)
  linarith only [h,h3,mul_le_mul_of_nonneg_right v (sq_nonneg (n:ℝ))]

theorem ajTwoFifths (hp : p.Prime) (hq : q.Prime) (pg : 3 ≤ p) (le : p ≤ q)
    (size : 10^19 ≤ 2*(p*q)) :
    let n := 2*(p*q)
    2 * ajNull n (2/5) < (1/4)*((n:ℝ)-1)^(1-3*(2/5:ℝ)) := by
  intro n
  have t : (10:ℝ)^19 ≤ n := by exact_mod_cast size
  have np : 0 < (n:ℝ) := by linarith
  have z : (6000:ℝ) < (n:ℝ)^(1/5:ℝ) := by
    apply (pow_lt_pow_iff_left₀ (by norm_num : (0:ℝ) ≤ 6000)
      (by positivity : 0 ≤ (n:ℝ)^(1/5:ℝ)) (by decide : (5:ℕ) ≠ 0)).mp
    rw [← Real.rpow_mul_natCast np.le,show (1/5:ℝ)*(↑(5:ℕ):ℝ) = 1 by norm_num,
      Real.rpow_one]
    exact lt_of_lt_of_le (by norm_num) t
  have bound : ((n:ℝ)^(2/5:ℝ))^6 * ajNull n (2/5) ≤ 750 * (n:ℝ)^2 :=
    ajSized size (ajB hp hq pg le size)
  refine lt_of_lt_of_le ?_ (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_nonpos (by linarith : 0 < (n:ℝ)-1)
      (by linarith : (n:ℝ)-1 ≤ n) (by norm_num : 1-3*(2/5:ℝ) ≤ 0)) (by norm_num))
  have eq : ((n:ℝ)^(2/5:ℝ))^6 * (n:ℝ)^(1-3*(2/5:ℝ)) = (n:ℝ)^2 * (n:ℝ)^(1/5:ℝ) := by
    rw [← Real.rpow_mul_natCast np.le,← Real.rpow_add np,← Real.rpow_two (n:ℝ),
      ← Real.rpow_add np]
    norm_num
  apply lt_of_mul_lt_mul_left _ (by positivity : (0:ℝ) ≤ ((n:ℝ)^(2/5:ℝ))^6)
  linarith only [bound,eq,mul_lt_mul_of_pos_left z (pow_pos np 2)]
#print axioms ajTwoFifths
end Pairing.Work.Growth
