import ADMargin

noncomputable section
namespace Pairing.Work.Growth
set_option maxHeartbeats 3200000

/-- The polynomial lower bound uses only 3 ≤ p ≤ q and 11 ≤ q. -/
private theorem adRightPoly (p q : ℝ) (lo : 3 ≤ p) (hi : p ≤ q) (big : 11 ≤ q) :
    3 * (6*p*q*(p+q+1) + 27*(p+q+1)^2) < 8*(p*q-1)*q^2 := by
  obtain ⟨x,hx,rfl⟩ := le_iff_exists_nonneg_add.mp lo
  obtain ⟨y,hy,rfl⟩ := le_iff_exists_nonneg_add.mp big
  have h : 0 ≤ 8 + y - x := by linarith
  have slack : 0 ≤ x*(279 + 18*y)*(8 + y - x) := by positivity
  apply sub_pos.mp
  apply lt_of_le_of_lt slack
  apply sub_pos.mp
  ring_nf
  positivity

/-- Strict margin at the root 4p, the upper end of the comparison interval. -/
theorem adRight {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (pg : 3 ≤ p) (le : p ≤ q)
    (big : 11 ≤ q) :
    ((↑(4*p:ℕ) : ℝ))^2 * (adS p q + 3 * adS p q ^ 2) <
      (2*(p:ℝ)*q-2) * 8 * Real.log ((↑(4*p:ℕ) : ℝ)/(2*p)) := by
  have pp : 0 < (p:ℝ) := by exact_mod_cast hp.pos
  have qp : 0 < (q:ℝ) := by exact_mod_cast hq.pos
  have lo : 3 ≤ (p:ℝ) := by exact_mod_cast pg
  have hi : (p:ℝ) ≤ q := by exact_mod_cast le
  have b : 11 ≤ (q:ℝ) := by exact_mod_cast big
  have hlog : (2:ℝ)/3 ≤ Real.log ((4*(p:ℝ))/(2*p)) := by
    rw [show (4*(p:ℝ))/(2*p) = 2 by field_simp; ring]
    linarith [Real.log_two_gt_d9]
  push_cast
  apply lt_of_lt_of_le _ (mul_le_mul_of_nonneg_left hlog (by nlinarith))
  unfold adS
  field_simp
  linarith only [adRightPoly p q lo hi b]

#print axioms adRight
end Pairing.Work.Growth
