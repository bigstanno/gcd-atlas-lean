import Dichotomy

noncomputable section
namespace Pairing.Work.Growth.Dichotomy.Tail
open Finset Board

variable {ι : Type} {f : ι → ℝ} {c : ι → ℕ} {C b : ℝ} {R n : ℕ}

def Cheap (c : ι → ℕ) (R : ℕ) : Prop := ∀ i, ∃ j, i ≠ j ∧ c j ≤ R

private theorem sortedGap (hf : ∀ i, 0 < f i) (cp : 0 < C) (hc : ∀ i, f i * c i = C)
    (cheap : Cheap c R) (hb : ∀ i j, i ≠ j → f i * f j ≤ b)
    (attain : ∃ i j, i ≠ j ∧ f i * f j = b)
    {i j : ι} (ord : f j ≤ f i) (loss : f i * f j < b) :
    (R+1 : ℝ) * (f i * f j) ≤ R*b := by
  have better : ∃ k, i ≠ k ∧ f j < f k := by
    by_contra! no
    obtain ⟨u,v,ne,e⟩ := attain
    have all (w) : f w ≤ f i := by
      by_cases h : i = w
      · rw [h]
      · exact (no w h).trans ord
    have bad : f u * f v ≤ f i * f j := by
      by_cases h : i = v
      · rw [mul_comm]
        exact mul_le_mul (all v) (no u (h.symm ▸ Ne.symm ne)) (hf u).le (hf i).le
      · exact mul_le_mul (all u) (no v h) (hf v).le (hf i).le
    exact (not_le_of_gt loss) (e ▸ bad)
  obtain ⟨k,ne,gt⟩ := better
  obtain ⟨z,nz,cz⟩ := cheap i
  have cmp {x y} (h : c x ≤ c y) : f y ≤ f x := by
    have py : 0 < (c y:ℝ) := by
      rw [← hc y] at cp
      exact pos_of_mul_pos_right cp (hf y).le
    apply le_of_mul_le_mul_right _ py
    rw [hc]
    exact (hc x).symm.le.trans (mul_le_mul_of_nonneg_left (by exact_mod_cast h) (hf x).le)
  have better' : ∃ x, i ≠ x ∧ f j < f x ∧ c x ≤ R := by
    rcases le_total (c k) R with h|h
    · exact ⟨k,ne,gt,h⟩
    · exact ⟨z,nz,gt.trans_le (cmp (cz.trans h)),cz⟩
  obtain ⟨x,nx,gx,lx⟩ := better'
  have q : c x < c j := lt_of_not_ge (fun h => gx.not_ge (cmp h))
  have r : (R+1:ℝ)*f j ≤ (R:ℝ)*f x := by
    have e := mul_le_mul_of_nonneg_left
      (show (c x:ℝ)+1 ≤ c j by exact_mod_cast q) (hf j).le
    rw [hc, ← hc x] at e
    nlinarith only [e,mul_nonneg (sub_nonneg.mpr (show (c x:ℝ) ≤ R by exact_mod_cast lx))
      (sub_nonneg.mpr gx.le)]
  exact (show (R+1:ℝ)*(f i*f j) ≤ R*(f i*f x) by
    simpa only [mul_left_comm (f i)] using mul_le_mul_of_nonneg_left r (hf i).le).trans
    (mul_le_mul_of_nonneg_left (hb i x nx) (Nat.cast_nonneg _))

theorem integerGap (hf : ∀ i, 0 < f i) (cp : 0 < C) (hc : ∀ i, f i * c i = C)
    (cheap : Cheap c R) (hb : ∀ i j, i ≠ j → f i * f j ≤ b)
    (attain : ∃ i j, i ≠ j ∧ f i * f j = b)
    {i j : ι} (loss : f i * f j < b) :
    (R+1 : ℝ) * (f i * f j) ≤ R*b := by
  rcases le_total (f j) (f i) with e|e
  · exact sortedGap hf cp hc cheap hb attain e loss
  · rw [mul_comm (f i)] at loss ⊢
    exact sortedGap hf cp hc cheap hb attain e loss

#print axioms integerGap
end Pairing.Work.Growth.Dichotomy.Tail
