import ADLower

noncomputable section
namespace Pairing.Work.Growth
set_option maxHeartbeats 3200000

def adS (p q : ℕ) : ℝ :=
  (3/2:ℝ)*(1/(p:ℝ)+1/(q:ℝ)+1/((p:ℝ)*q))

private def adNumer (p q : ℝ) : ℝ :=
  6*p*q*(p+q+1) + 27*(p+q+1)^2

private theorem adFarPoly (p q : ℝ) (lo : 5 ≤ p) (hi : p ≤ q) (big : 11 ≤ q) :
    27*adNumer p q < 64*(p*q-1)*q^2 := by
  obtain ⟨x,hx,rfl⟩ := le_iff_exists_nonneg_add.mp lo
  obtain ⟨y,hy,rfl⟩ := le_iff_exists_nonneg_add.mp big
  have h : 0 ≤ 6 + y - x := by linarith
  have slack : 0 ≤ x*(2511 + 162*y)*(6 + y - x) := by positivity
  apply sub_pos.mp
  apply lt_of_le_of_lt slack
  apply sub_pos.mp
  unfold adNumer
  ring_nf
  positivity

private theorem adNearPoly (p q : ℝ) (lo : 11 ≤ p) (gap : p + 2 ≤ q) (hi : 2*q ≤ 3*p) :
    q*adNumer p q < 16*(p*q-1)*(q-p)*p^2 := by
  obtain ⟨x,hx,rfl⟩ := le_iff_exists_nonneg_add.mp lo
  obtain ⟨y,hy,rfl⟩ := le_iff_exists_nonneg_add.mp gap
  have h : 0 ≤ x+7-2*y := by linarith
  have slack : 0 ≤ y^2*(3*x+93/2)*(x+7-2*y) := by positivity
  apply sub_pos.mp
  apply lt_of_le_of_lt slack
  apply sub_pos.mp
  unfold adNumer
  ring_nf
  positivity

private theorem adSFormula (p q : ℕ) (hp : 0 < (p:ℝ)) (hq : 0 < (q:ℝ)) :
    adS p q + 3 * adS p q ^ 2 = adNumer p q / (4*(p:ℝ)^2*(q:ℝ)^2) := by
  unfold adS adNumer
  field_simp
  ring

private theorem adMargin3 (q : ℕ) (big : 11 ≤ (q:ℝ)) :
    (12:ℝ)^2 * (adS 3 q + 3 * adS 3 q ^ 2) < (2*3*(q:ℝ)-2) * 8 * Real.log (12/(2*3)) := by
  have qp : 0 < (q:ℝ) := by linarith
  have hs : adS 3 q ≤ 15/22 := by
    unfold adS
    push_cast
    field_simp
    linarith
  have hn : 0 ≤ adS 3 q := by unfold adS; positivity
  have hl : 2/3 ≤ Real.log (12/(2*3)) := by
    rw [show (12:ℝ)/(2*3) = 2 by norm_num]
    linarith [Real.log_two_gt_d9]
  calc
    _ ≤ (12:ℝ)^2 * (15/22 + 3 * (15/22)^2) := by gcongr
    _ < (2*3*(q:ℝ)-2) * 8 * (2/3) := by linarith
    _ ≤ _ := mul_le_mul_of_nonneg_left hl (by linarith)

private theorem adMarginFar (p q : ℕ) (lo : 5 ≤ (p:ℝ)) (hi : (p:ℝ) ≤ q) (big : 11 ≤ (q:ℝ)) :
    (3*(p:ℝ))^2 * (adS p q + 3 * adS p q ^ 2) <
      (2*(p:ℝ)*q-2) * 8 * Real.log ((3*(p:ℝ))/(2*p)) := by
  have hp : 0 < (p:ℝ) := by linarith
  have hq : 0 < (q:ℝ) := by linarith
  have hlog : (1:ℝ)/3 ≤ Real.log ((3*(p:ℝ))/(2*p)) := by
    apply le_trans _ (Real.one_sub_inv_le_log_of_pos (by positivity))
    field_simp
    norm_num
  apply lt_of_lt_of_le _ (mul_le_mul_of_nonneg_left hlog (by nlinarith))
  rw [adSFormula p q hp hq]
  field_simp
  linarith only [adFarPoly p q lo hi big]

private theorem adMarginNear (p q : ℕ) (lo : 11 ≤ (p:ℝ)) (gap : (p:ℝ) + 2 ≤ q)
    (hi : 2*(q:ℝ) ≤ 3*p) :
    (2*(q:ℝ))^2 * (adS p q + 3 * adS p q ^ 2) <
      (2*(p:ℝ)*q-2) * 8 * Real.log ((2*(q:ℝ))/(2*p)) := by
  have hp : 0 < (p:ℝ) := by linarith
  have hq : 0 < (q:ℝ) := by linarith
  have hlog : ((q:ℝ)-p)/q ≤ Real.log ((2*(q:ℝ))/(2*p)) := by
    apply le_trans _ (Real.one_sub_inv_le_log_of_pos (by positivity))
    field_simp
    linarith
  apply lt_of_lt_of_le _ (mul_le_mul_of_nonneg_left hlog (by nlinarith))
  rw [adSFormula p q hp hq]
  field_simp
  linarith only [adNearPoly p q lo gap hi]

theorem adMargin {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (pg : 3 ≤ p) (le : p ≤ q)
    (big : 11 ≤ q) :
    (adNext p q : ℝ)^2 * (adS p q + 3 * adS p q ^ 2) <
      (2*(p:ℝ)*q-2) * 8 * Real.log ((adNext p q:ℝ)/(2*p)) := by
  have b : 11 ≤ (q:ℝ) := by exact_mod_cast big
  by_cases ps : p = 3
  · subst p
    have e : adNext 3 q = 12 := by unfold adNext; split_ifs <;> omega
    rw [e]
    push_cast
    exact adMargin3 q b
  have oddp := hp.odd_of_ne_two (by omega)
  have oddq := hq.odd_of_ne_two (by omega)
  obtain ⟨i,ei⟩ := oddp
  obtain ⟨j,ej⟩ := oddq
  have lo : 5 ≤ p := by omega
  by_cases near : p ≠ q ∧ 2*q ≤ 3*p
  · have e : adNext p q = 2*q := by unfold adNext; split_ifs <;> omega
    have he : 11 ≤ p := by
      by_contra! bad
      have eq : p = 9 := by omega
      exact (by decide : ¬ Nat.Prime 9) (eq ▸ hp)
    have g : p + 2 ≤ q := by omega
    rw [e]
    push_cast
    exact adMarginNear p q (by exact_mod_cast he) (by exact_mod_cast g)
      (by exact_mod_cast near.2)
  · have e : adNext p q = 3*p := by unfold adNext; split_ifs <;> omega
    rw [e]
    push_cast
    exact adMarginFar p q (by exact_mod_cast lo) (by exact_mod_cast le) b

#print axioms adMargin
end Pairing.Work.Growth
