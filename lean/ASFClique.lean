import ASFCone
import ASFNull
noncomputable section
namespace Pairing.Work.Growth
open Finset
set_option maxHeartbeats 2600000
variable {p q : ℕ} {a : ℝ} {K : Finset ℕ}

/-- For the larger p, use a finer ratio bound in the transition region
2400 ≤ 2p ≤ 4096, keeping the uniform estimate valid all the way to p=q. -/
theorem asfCliqueUpper {x y : ℝ} (ey : y = (↑(2*p:ℕ):ℝ))
    (big : 10^7 ≤ x) (h : 6 ≤ y) (sq : y^2 ≤ 2*x)
    (lo : 2/5 ≤ a) (hi : a ≤ 1/2) :
    let u := y^(1/4:ℝ)
    let w := 4*(u-1)
    asfFactor p*x^(1-3*a) ≤ (y^(6*a))⁻¹ * (y^(3/2:ℝ) * (w*(w-1))) := by
  intro u w
  have yp : 0 < y := by linarith
  have xp : 0 < x := by linarith
  have up : 0 < u := by unfold u; positivity
  have eq : u^4 = y := by
    unfold u
    rw [← Real.rpow_mul_natCast yp.le,show (1/4:ℝ)*(↑(4:ℕ):ℝ)=1 by norm_num,Real.rpow_one]
  have ul : 313/200 ≤ u := by
    apply (pow_le_pow_iff_left₀ (by norm_num : (0:ℝ) ≤ 313/200) up.le (by decide : (4:ℕ) ≠ 0)).mp
    rw [eq]
    linarith
  let t := 1-3*a
  have t0 : t ≤ -(1/5:ℝ) := by unfold t; linarith
  have tl : -(1/2:ℝ) ≤ t := by unfold t; linarith
  have sp : 0 < y^2 := by positivity
  have rel : (y^(6*a))⁻¹ * (y^(3/2:ℝ) * (w*(w-1))) =
      (y^2)^t * (w*(w-1)/u^2) := by
    have e : (y^(6*a))⁻¹ * (y^(3/2:ℝ)*u^2) = (y^2)^t := by
      unfold u t
      rw [← Real.rpow_neg yp.le,← Real.rpow_mul_natCast yp.le,← Real.rpow_add yp,
          ← Real.rpow_add yp,← Real.rpow_natCast_mul yp.le]
      congr 1
      push_cast
      ring
    rw [← e]
    field_simp
  rw [rel]
  change asfFactor p*x^t ≤ _
  unfold asfFactor
  split
  case isFalse hsmall =>
    have small : y ≤ 2400 := by
      rw [ey]
      exact_mod_cast (show 2*p ≤ 2400 by omega)
    exact asfSmallClique big yp small ul eq t0
  case isTrue hbig =>
    by_cases state : 4096 ≤ y
    · have hu : 8 ≤ u := by
        apply (pow_le_pow_iff_left₀ (by norm_num : (0:ℝ) ≤ 8) up.le (by decide : (4:ℕ)≠0)).mp
        rw [eq]
        linarith
      have cmp : (7/10)*x^t ≤ (y^2)^t := by
        have s : y^2 ≤ (100/49)*x := by linarith
        refine le_trans ?_ (Real.rpow_le_rpow_of_nonpos sp s (by linarith))
        rw [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 100/49) xp.le]
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        refine le_trans ?_ (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 100/49) tl)
        rw [Real.rpow_neg (by norm_num : (0:ℝ) ≤ 100/49),← Real.sqrt_eq_rpow,
          show (100/49:ℝ) = (10/7)^2 by norm_num,Real.sqrt_sq (by norm_num : (0:ℝ) ≤ 10/7)]
        norm_num
      have wlo : 165/14 ≤ w*(w-1)/u^2 := by
        rw [le_div_iff₀ (by positivity : 0 < u^2)]
        unfold w
        nlinarith only [hu,sq_nonneg (u-8)]
      linarith only [mul_le_mul cmp wlo (by norm_num) (by positivity)]
    · have yu : y ≤ 4096 := le_of_not_ge state
      have yl : 2400 ≤ y := by
        rw [ey]
        exact_mod_cast (show 2400 ≤ 2*p by omega)
      have hu : 69/10 ≤ u := by
        apply (pow_le_pow_iff_left₀ (by norm_num : (0:ℝ) ≤ 69/10) up.le (by decide : (4:ℕ)≠0)).mp
        rw [eq]
        linarith
      have cmp : (3/4)*x^t ≤ (y^2)^t := by
        have s : y^2 ≤ (16/9)*x :=
          (pow_le_pow_left₀ yp.le yu 2).trans (by linarith)
        refine le_trans ?_ (Real.rpow_le_rpow_of_nonpos sp s (by linarith))
        rw [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 16/9) xp.le]
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        refine le_trans ?_ (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 16/9) tl)
        rw [Real.rpow_neg (by norm_num : (0:ℝ) ≤ 16/9),← Real.sqrt_eq_rpow,
          show (16/9:ℝ) = (4/3)^2 by norm_num,Real.sqrt_sq (by norm_num : (0:ℝ) ≤ 4/3)]
        norm_num
      have wlo : 11 ≤ w*(w-1)/u^2 := by
        rw [le_div_iff₀ (by positivity : 0 < u^2)]
        unfold w
        nlinarith only [hu,sq_nonneg (u-69/10)]
      linarith only [mul_le_mul cmp wlo (by norm_num) (by positivity)]

#print axioms asfCliqueUpper
end Pairing.Work.Growth
