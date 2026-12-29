import ANMiddle
import ANSize

noncomputable section
namespace Pairing.Work.Growth
open Finset
set_option maxHeartbeats 1400000

private theorem aoTailRatio {a : ℝ} {d : ℕ} (hd : 1 ≤ d) :
    (d:ℝ)^(2*a) / (d:ℝ) ≤ 1 / (d:ℝ)^(1-2*a) := by
  have dp : (0:ℝ) < d := by exact_mod_cast hd
  rw [div_le_div_iff₀ dp (by positivity)]
  apply le_of_eq
  rw [← Real.rpow_add dp,show 2*a+(1-2*a) = 1 by ring,Real.rpow_one,one_mul]

/-- A tangent at one controls the difference of two successive reciprocal powers. -/
private theorem aoTailStep {x t : ℝ} (hx : 0 < x) (tp : 0 < t) (tu : t ≤ 1) :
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

private theorem aoPartialTail {a : ℝ} {k m : ℕ} (ap : 0 < a) (au : 2*a < 1)
    (kp : 1 ≤ k) (km : k ≤ m) :
    ∑ d ∈ Icc (k+1) m, (d:ℝ)^(2*a) / (d:ℝ)^2 ≤
      1 / ((1-2*a) * (k:ℝ)^(1-2*a)) - 1 / ((1-2*a) * (m:ℝ)^(1-2*a)) := by
  induction m, km using Nat.le_induction with
  | base => simp
  | succ m hm ih =>
    have mp : (0:ℝ) < m := by exact_mod_cast kp.trans hm
    have term : (↑(m+1:ℕ):ℝ)^(2*a) / (↑(m+1:ℕ):ℝ)^2 ≤
        1 / ((1-2*a) * (m:ℝ)^(1-2*a)) - 1 / ((1-2*a) * ((m:ℝ)+1)^(1-2*a)) := by
      rw [sq, ← div_div]
      refine (div_le_div_of_nonneg_right (aoTailRatio (a:=a) (Nat.succ_pos m)) (Nat.cast_nonneg _)).trans ?_
      rw [Nat.cast_succ]
      exact aoTailStep mp (by linarith) (by linarith)
    rw [sum_Icc_succ_top (by omega),Nat.cast_succ]
    rw [Nat.cast_succ] at term
    linarith only [term,ih]

/-- Uniform bound for the full power tail, including empty intervals. -/
theorem aoTail {a : ℝ} {k m : ℕ} (ap : 0 < a) (au : 2*a < 1) (kp : 1 ≤ k) :
    ∑ d ∈ Finset.Icc (k+1) m, (d:ℝ)^(2*a) / (d:ℝ)^2 ≤ 1 / ((1-2*a) * (k:ℝ)^(1-2*a)) := by
  have tp := sub_pos.mpr au
  rcases le_or_gt k m with km | km
  · exact (aoPartialTail ap au kp km).trans (sub_le_self _ (by positivity))
  · rw [Icc_eq_empty_of_lt (by omega : m < k+1),sum_empty]
    positivity

theorem aoHarmonic {n : ℕ} (hn : 1 ≤ n) :
    (∑ i ∈ Icc 1 n, (1:ℝ) / i) ≤ 1 + Real.log n := by
  induction n, hn using Nat.le_induction with
  | base => norm_num
  | succ n hn ih =>
    have hp : 0 < (n:ℝ) := by exact_mod_cast hn
    have hq : 0 < (n:ℝ)+1 := by positivity
    have h := Real.log_le_sub_one_of_pos (div_pos hp hq)
    rw [Real.log_div hp.ne' hq.ne'] at h
    have eq : (n:ℝ)/(n+1) + 1/(n+1) = 1 := by rw [← add_div,div_self hq.ne']
    rw [sum_Icc_succ_top (by omega),Nat.cast_succ]
    linarith only [ih,h,eq]

#print axioms aoTail
end Pairing.Work.Growth
