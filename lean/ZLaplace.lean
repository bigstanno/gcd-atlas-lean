import ZConvex
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Group.Integral

noncomputable section
namespace Pairing.Work.Growth
open MeasureTheory

/-- The bilateral exponential integral of a translated positive-part square.
The normalization is finite, strictly positive and independent of the shift. -/
theorem zLaplace {a : ℝ} (ha : 0 < a) :
    ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ,
      Integrable (fun t : ℝ => Real.exp (a*t) * (max (x-t) 0)^2) ∧
      (∫ t : ℝ, Real.exp (a*t) * (max (x-t) 0)^2) = C * Real.exp (a*x) := by
  let f (y : ℝ) := Real.exp (-a*y) * (max y 0)^2
  have int : Integrable f := by
    have onPos := integrableOn_rpow_mul_exp_neg_mul_rpow
      (by norm_num : (-1:ℝ) < 2) (by norm_num : (0:ℝ) < 1) ha
    have eq : f = (Set.Ioi (0:ℝ)).indicator
        (fun y => y^(2:ℝ) * Real.exp (-a*y^(1:ℝ))) := by
      funext y
      by_cases hy : 0 < y
      · rw [Set.indicator_of_mem (Set.mem_Ioi.mpr hy),Real.rpow_two,Real.rpow_one]
        simp only [f,max_eq_left hy.le,mul_comm]
      · rw [Set.indicator_of_notMem (mt Set.mem_Ioi.mp hy)]
        simp [f,max_eq_right (le_of_not_gt hy)]
    rw [eq]
    exact (integrable_indicator_iff measurableSet_Ioi).mpr onPos
  have cont : Continuous f := by unfold f; fun_prop
  have nn : 0 ≤ f := fun y => mul_nonneg (Real.exp_pos _).le (sq_nonneg _)
  have nz : f 1 ≠ 0 := by simp [f]
  refine ⟨∫ y, f y, integral_pos_of_integrable_nonneg_ne_zero cont int nn nz, ?_⟩
  intro x
  have shift : (fun t : ℝ => Real.exp (a*t) * (max (x-t) 0)^2) =
      (fun t : ℝ => f (x-t) * Real.exp (a*x)) := by
    funext t
    unfold f
    rw [mul_right_comm,← Real.exp_add,show -a*(x-t)+a*x = a*t by ring]
  rw [shift]
  refine ⟨(int.comp_sub_left x).mul_const _,?_⟩
  rw [integral_mul_const,integral_sub_left_eq_self f volume x]

#print axioms zLaplace
end Pairing.Work.Growth
