import AMHCoeffs
import AMHBound
noncomputable section
namespace Pairing.Work.Growth
open Finset
set_option maxHeartbeats 2400000
variable {p q n : ℕ}

theorem amhSized {c b : ℝ} (size : 10^11 ≤ n) (hB : ahB n (3/8) ≤ b)
    (rule : (b = 7/4 ∧ c = 101) ∨ (b = 12/5 ∧ c = 190)) :
    ((n:ℝ)^(3/8:ℝ))^6 * ajNull n (3/8) ≤ c * (n:ℝ)^2 := by
  have hn : 4 ≤ n := by omega
  have h := ajNullBound (a:=3/8) hn (by norm_num) (by norm_num)
  have bn := ahBOne hn (by norm_num : (0:ℝ) < 3/8)
  have h1 := mul_le_mul_of_nonneg_right (alhA hn) (sq_nonneg (n:ℝ))
  have h2 := pow_le_pow_left₀ (show 0 ≤ (n:ℝ) * ahB n (3/8) by positivity)
    (mul_le_mul_of_nonneg_left hB (Nat.cast_nonneg n)) 2
  have h3 := mul_le_mul h1 h2 (sq_nonneg _) (by positivity)
  have t : (10:ℝ)^11 ≤ n := by exact_mod_cast size
  have v : 5*b^2 * (n:ℝ)^2 ≤ c * ((1-(3/8:ℝ))^4 * ahPop n) := by
    unfold ahPop
    rcases rule with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;>
      nlinarith [mul_nonneg (Nat.cast_nonneg n) (show 0 ≤ (n:ℝ)-1000 by linarith)]
  have hp := ahPopPos hn
  apply le_of_mul_le_mul_right _ (show 0 < (1-(3/8:ℝ))^4 * ahPop n by positivity)
  linarith only [h,h3,mul_le_mul_of_nonneg_right v (sq_nonneg (n:ℝ))]

theorem amhThreeEighths (hp : p.Prime) (hq : q.Prime) (pg : 3 ≤ p) (le : p ≤ q)
    (size : 10^11 ≤ 2*(p*q)) :
    let n := 2*(p*q)
    2 * ajNull n (3/8) < amhFactor (↑(2*p:ℕ):ℝ)*((n:ℝ)-1)^(1-3*(3/8:ℝ)) := by
  intro n
  have t : (10:ℝ)^11 ≤ n := by exact_mod_cast size
  have np : 0 < (n:ℝ) := by linarith
  have z : (23:ℝ) < (n:ℝ)^(1/8:ℝ) := by
    apply (pow_lt_pow_iff_left₀ (by norm_num : (0:ℝ) ≤ 23)
      (by positivity : 0 ≤ (n:ℝ)^(1/8:ℝ)) (by decide : (8:ℕ) ≠ 0)).mp
    rw [← Real.rpow_mul_natCast np.le,show (1/8:ℝ)*(↑(8:ℕ):ℝ) = 1 by norm_num,
      Real.rpow_one]
    exact lt_of_lt_of_le (by norm_num) t
  have bound := amhB hp hq pg le size
  have pp : 0 ≤ amhFactor (↑(2*p:ℕ):ℝ) := le_trans (by norm_num) (amhFactorLo _)
  refine lt_of_lt_of_le ?_ (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_nonpos (by linarith : 0 < (n:ℝ)-1)
      (by linarith : (n:ℝ)-1 ≤ n) (by norm_num : 1-3*(3/8:ℝ) ≤ 0)) pp)
  have eq : ((n:ℝ)^(3/8:ℝ))^6 * (n:ℝ)^(1-3*(3/8:ℝ)) = (n:ℝ)^2 * (n:ℝ)^(1/8:ℝ) := by
    rw [← Real.rpow_mul_natCast np.le,← Real.rpow_add np,← Real.rpow_two (n:ℝ),
      ← Real.rpow_add np]
    norm_num
  apply lt_of_mul_lt_mul_left _ (by positivity : (0:ℝ) ≤ ((n:ℝ)^(3/8:ℝ))^6)
  unfold amhFactor
  by_cases big : 16384 ≤ 2*p
  · rw [ite_eq_left big] at bound
    rw [ite_eq_left (by exact_mod_cast big : (16384:ℝ) ≤ (↑(2*p:ℕ):ℝ))]
    have cert := amhSized (n:=n) (c:=101) size bound (Or.inl ⟨rfl,rfl⟩)
    linarith only [cert,eq,pow_pos np 2,mul_lt_mul_of_pos_left z (pow_pos np 2)]
  · rw [ite_eq_right big] at bound
    rw [ite_eq_right (by exact_mod_cast big : ¬ (16384:ℝ) ≤ (↑(2*p:ℕ):ℝ))]
    have cert := amhSized (n:=n) (c:=190) size bound (Or.inr ⟨rfl,rfl⟩)
    linarith only [cert,eq,pow_pos np 2,mul_lt_mul_of_pos_left z (pow_pos np 2)]
#print axioms amhThreeEighths
end Pairing.Work.Growth
