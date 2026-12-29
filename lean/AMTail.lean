import ALHMain

noncomputable section
namespace Pairing.Work.Growth
open Finset
set_option maxHeartbeats 1400000

private theorem amTailRatio {a : ℝ} {d : ℕ} (ap : 0 < a) (hd : 1 ≤ d) :
    afJ a d / (d:ℝ) ≤ 1 / (d:ℝ)^(1-2*a) := by
  have dp : (0:ℝ) < d := by exact_mod_cast hd
  rw [div_le_div_iff₀ dp (by positivity)]
  refine (mul_le_mul_of_nonneg_right (ahJLe hd ap)
    (by positivity : 0 ≤ (d:ℝ)^(1-2*a))).trans_eq ?_
  rw [← Real.rpow_add dp,show 2*a+(1-2*a) = 1 by ring,Real.rpow_one,one_mul]

/-- A tangent at one controls the difference of two successive reciprocal powers. -/
private theorem amTailStep {x t : ℝ} (hx : 0 < x) (tp : 0 < t) (tu : t ≤ 1) :
    (1/(x+1)^t)/(x+1) ≤ 1/(t*x^t) - 1/(t*(x+1)^t) := by
  have xp : 0 < x+1 := by positivity
  have h : -1 ≤ -(1 / (x+1)) :=
    neg_le_neg ((div_le_one xp).mpr (by linarith))
  have y := rpow_one_add_le_one_add_mul_self h tp.le tu
  rw [show 1+ -(1/(x+1)) = x/(x+1) by field_simp; ring, Real.div_rpow hx.le xp.le] at y
  have z := mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow hx.le (show x ≤ x+1 by linarith) tp.le) tp.le
  field_simp at y ⊢
  linarith only [y,z]

private theorem amPartialTail {a : ℝ} {k m : ℕ} (ap : 0 < a) (au : 2*a < 1)
    (kp : 1 ≤ k) (km : k ≤ m) :
    ∑ d ∈ Icc (k+1) m, afJ a d / (d:ℝ)^2 ≤
      1 / ((1-2*a) * (k:ℝ)^(1-2*a)) - 1 / ((1-2*a) * (m:ℝ)^(1-2*a)) := by
  induction m, km using Nat.le_induction with
  | base => simp
  | succ m hm ih =>
    have mp : (0:ℝ) < m := by exact_mod_cast kp.trans hm
    have term : afJ a (m+1) / (↑(m+1:ℕ):ℝ)^2 ≤
        1 / ((1-2*a) * (m:ℝ)^(1-2*a)) - 1 / ((1-2*a) * ((m:ℝ)+1)^(1-2*a)) := by
      rw [sq, ← div_div]
      refine (div_le_div_of_nonneg_right (amTailRatio ap (Nat.succ_pos m)) (Nat.cast_nonneg _)).trans ?_
      rw [Nat.cast_succ]
      exact amTailStep mp (by linarith) (by linarith)
    rw [sum_Icc_succ_top (by omega),Nat.cast_succ]
    rw [Nat.cast_succ] at term
    linarith only [term,ih]

/-- Uniform bound for the Jordan-weighted tail, including empty intervals. -/
theorem amTail {a : ℝ} {k m : ℕ} (ap : 0 < a) (au : 2*a < 1) (kp : 1 ≤ k) :
    ∑ d ∈ Finset.Icc (k+1) m, afJ a d / (d:ℝ)^2 ≤ 1 / ((1-2*a) * (k:ℝ)^(1-2*a)) := by
  have tp := sub_pos.mpr au
  rcases le_or_gt k m with km | km
  · exact (amPartialTail ap au kp km).trans (sub_le_self _ (by positivity))
  · rw [Icc_eq_empty_of_lt (by omega : m < k+1),sum_empty]
    positivity

#print axioms amTail
end Pairing.Work.Growth
