import ARHigh
noncomputable section
namespace Pairing.Work.Growth
set_option maxHeartbeats 2700000

/-- A rational certificate on each range, simultaneously bounding u^3 and
the clique coefficient. Multiplying the latter bound by x^(1/5) supplies
the fixed coefficient 12 when y^2 ≤ x and x ≥ 10^7. -/
private theorem asfCone {u : ℝ} (lo : 313/200 ≤ u) (hi : u ≤ 7) :
    ∃ c : ℝ, 0 < c ∧ u^3 ≤ (25*c/12)^5 ∧
      c*u ≤ (4*(u-1))*(4*(u-1)-1)/u^2 := by
  have up : 0 < u := by linarith
  rcases le_total u 2 with h|h
  · refine ⟨17/23, by norm_num,
      (pow_le_pow_left₀ up.le h 3).trans (by norm_num), ?_⟩
    rw [le_div_iff₀ (by positivity)]
    have g := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 313/200) lo 2
    nlinarith only [lo,sq_nonneg (u-313/200), mul_nonneg (sub_nonneg.mpr g) (sub_nonneg.mpr h)]
  rcases le_total u 3 with i|i
  · refine ⟨1, by norm_num,
      (pow_le_pow_left₀ up.le i 3).trans (by norm_num), ?_⟩
    rw [le_div_iff₀ (by positivity)]
    nlinarith only [h,sq_nonneg (u-2),mul_nonneg (sq_nonneg u) (sub_nonneg.mpr i)]
  refine ⟨39/25, by norm_num,
    (pow_le_pow_left₀ up.le hi 3).trans (by norm_num), ?_⟩
  rw [le_div_iff₀ (by positivity)]
  rcases le_total u 5 with j|j
  · have g := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 3) i 2
    nlinarith only [j,sq_nonneg (u-3),mul_nonneg (sub_nonneg.mpr g) (sub_nonneg.mpr j)]
  · have g := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 5) j 2
    nlinarith only [hi,sq_nonneg (u-7),mul_nonneg (sub_nonneg.mpr g) (sub_nonneg.mpr hi)]

theorem asfSmallClique {u x y t : ℝ} (big : 10^7 ≤ x) (hp : 0 < y) (small : y ≤ 2400)
    (lo : 313/200 ≤ u) (eq : u^4 = y) (t0 : t ≤ -(1/5:ℝ)) :
    12*x^t ≤ (y^2)^t * ((4*(u-1))*(4*(u-1)-1)/u^2) := by
  have xp : 0 < x := by linarith
  have up : 0 < u := by linarith
  have sp : 0 < y^2 := by positivity
  have hi : u ≤ 7 := by
    apply (pow_le_pow_iff_left₀ up.le (by norm_num : (0:ℝ) ≤ 7) (by decide : (4:ℕ) ≠ 0)).mp
    rw [eq]
    linarith
  obtain ⟨c,cp,cube,clique⟩ := asfCone lo hi
  have sm : y^2 ≤ x := (pow_le_pow_left₀ hp.le small 2).trans (by linarith)
  have cmp := Real.rpow_le_rpow_of_exponent_le ((one_le_div sp).mpr sm) t0
  rw [Real.div_rpow xp.le sp.le,Real.rpow_neg (div_pos xp sp).le,
    Real.div_rpow xp.le sp.le,inv_div] at cmp
  have b : (y^2)^(1/5:ℝ) ≤ 25*c/12*u := by
    apply (pow_le_pow_iff_left₀ (by positivity : 0 ≤ (y^2)^(1/5:ℝ))
      (by positivity : 0 ≤ 25*c/12*u) (by decide : (5:ℕ)≠0)).mp
    rw [← Real.rpow_mul_natCast sp.le,show (1/5:ℝ)*(↑(5:ℕ):ℝ)=1 by norm_num,
      Real.rpow_one,← eq,mul_pow]
    linarith only [mul_le_mul_of_nonneg_right cube (pow_pos up 5).le]
  have z : 25 ≤ x^(1/5:ℝ) := by
    apply (pow_le_pow_iff_left₀ (by norm_num : (0:ℝ) ≤ 25)
      (by positivity : 0 ≤ x^(1/5:ℝ)) (by decide : (5:ℕ)≠0)).mp
    rw [← Real.rpow_mul_natCast xp.le,show (1/5:ℝ)*(↑(5:ℕ):ℝ)=1 by norm_num,Real.rpow_one]
    linarith
  have cb := cmp.trans (div_le_div₀ (by positivity : 0 ≤ 25*c/12*u) b (by norm_num) z)
  rw [div_le_iff₀ (by positivity)] at cb
  linarith only [cb,mul_le_mul_of_nonneg_left clique (show 0 ≤ (y^2)^t by positivity)]

#print axioms asfSmallClique
end Pairing.Work.Growth
