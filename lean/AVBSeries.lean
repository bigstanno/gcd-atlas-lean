import AVBBridge
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.PSeries

noncomputable section
namespace Pairing.Work.Growth
open Finset Board Filter
open scoped Topology
set_option maxHeartbeats 1800000
variable {q k d h m : ℕ}

private theorem avbDiagLimit (hd : 0 < d) :
    Tendsto (fun q => ∑ i ∈ range (6*q-1), avbOne q d i ^ 2) atTop (𝓝 0) := by
  have h : Tendsto (fun q => 6 / avbN q) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop avbNGrow
  have high := h.mul (avbInnerLimit hd)
  rw [zero_mul] at high
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds high
    (Eventually.of_forall (fun _ => sum_nonneg (fun _ _ => sq_nonneg _)))
    ((eventually_gt_atTop 0).mono fun q hq => ?_)
  rw [avbInner,mul_sum]
  exact sum_le_sum fun i _ => by
    rw [sq]
    exact mul_le_mul_of_nonneg_right (avbOneBound hq d i) (avbOneNN q d i)

theorem avbTermLimit (d : ℕ) :
    Tendsto (fun q => avbTerm q d) atTop (𝓝 (afJ (1/3) d * (3 * avbA d / d)^2)) := by
  by_cases hd : d = 0
  · subst d
    have z (q : ℕ) : avbTerm q 0 = 0 := avbTermOutside (by simp)
    simp only [z,Nat.cast_zero,div_zero,zero_pow (by decide : (2:ℕ) ≠ 0),mul_zero]
    exact tendsto_const_nhds
  have dp := Nat.pos_of_ne_zero hd
  have h := ((avbInnerLimit dp).pow 2).sub (avbDiagLimit dp)
  rw [sub_zero] at h
  simp_rw [avbTerm,avbOffEq]
  exact h.const_mul _

theorem avbJordanBound (hd : 0 < d) :
    afJ (1/3) d ≤ (d:ℝ)^(2/3:ℝ) := by
  have ha : (0:ℝ) < 1/3 := by norm_num
  rw [show (2:ℝ)/3=2*(1/3) by ring,← afJSum ha hd]
  exact single_le_sum (f:=afJ (1/3))
    (fun _ hi => (afJPos ha (Nat.pos_of_mem_divisors hi)).le)
    (Nat.mem_divisors.mpr ⟨dvd_refl _,hd.ne'⟩)

/-- A summable bound valid even as q grows with d. -/
theorem avbTermBound (hq : 0 < q) (d : ℕ) :
    ‖avbTerm q d‖ ≤ 324 * (1 / (d:ℝ)^(4/3:ℝ)) := by
  by_cases hd : d = 0
  · subst d
    rw [avbTermOutside (by simp : 0 ∉ Icc 1 (6*q-1)),norm_zero]
    positivity
  have dp := Nat.pos_of_ne_zero hd
  have rp : (0:ℝ) < d := by positivity
  have jp := afJPos (by norm_num : (0:ℝ) < 1/3) dp
  have nn : 0 ≤ avbOff q d := sum_nonneg fun _ _ =>
    mul_nonneg (avbOneNN _ _ _) (avbOneNN _ _ _)
  have off : avbOff q d ≤ (18 / (d:ℝ))^2 := by
    rw [avbOffEq]
    exact (sub_le_self _ (sum_nonneg (fun _ _ => sq_nonneg _))).trans
      (pow_le_pow_left₀ (avbInnerNN _ _) (avbInnerBound hq dp) _)
  rw [avbTerm,Real.norm_of_nonneg (mul_nonneg jp.le nn)]
  refine (mul_le_mul (avbJordanBound dp) off nn (by positivity)).trans_eq ?_
  have eq : (d:ℝ)^(2/3:ℝ) * (d:ℝ)^(4/3:ℝ) = (d:ℝ)^2 := by
    rw [← Real.rpow_add rp,show (2:ℝ)/3+4/3=2 by norm_num,Real.rpow_two]
  field_simp
  nlinarith only [eq]

private theorem avbBoundSum :
    Summable (fun d : ℕ => 324 * (1 / (d:ℝ)^(4/3:ℝ))) :=
  (Real.summable_one_div_nat_rpow.mpr (by norm_num : (1:ℝ) < 4/3)).mul_left _

theorem avbSummable :
    Summable (fun d : ℕ => afJ (1/3) d * (3 * avbA d / d)^2) :=
  Summable.of_norm_bounded avbBoundSum (fun d =>
    le_of_tendsto (avbTermLimit d).norm
      ((eventually_gt_atTop 0).mono fun _ hq => avbTermBound hq d))

theorem avbSeries :
    Tendsto (fun q => ∑' d : ℕ, avbTerm q d) atTop (𝓝 avbLimit) :=
  tendsto_tsum_of_dominated_convergence avbBoundSum avbTermLimit
    ((eventually_gt_atTop 0).mono fun _ hq => avbTermBound hq)

#print axioms avbTermLimit
#print axioms avbJordanBound
#print axioms avbTermBound
#print axioms avbSummable
#print axioms avbSeries
end Pairing.Work.Growth
