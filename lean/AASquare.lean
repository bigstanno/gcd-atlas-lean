import AAEarly
import AAFacts
import Mathlib.Analysis.Calculus.Deriv.MeanValue
noncomputable section
namespace Pairing.Work.Growth
open Board Finset Equiv Filter
open scoped Topology
set_option maxHeartbeats 3200000
set_option maxRecDepth 18000


/-- The derivative also exists at the join, where both slopes are zero. -/
theorem aaSquare (c x : ℝ) :
    HasDerivAt (fun t => (max (t-c) 0)^2) (2 * max (x-c) 0) x := by
  rcases lt_trichotomy x c with lt|eq|gt
  · rw [max_eq_right (sub_nonpos.mpr lt.le),mul_zero]
    refine (hasDerivAt_const x (0:ℝ)).congr_of_eventuallyEq ?_
    filter_upwards [gt_mem_nhds lt] with y hy
    simp [max_eq_right (sub_nonpos.mpr (le_of_lt hy))]
  · subst x
    rw [hasDerivAt_iff_tendsto_slope, slope_fun_def_field]
    have a : Continuous (fun t : ℝ => max (t-c) 0) := by fun_prop
    have b := (a.tendsto c).mono_left (nhdsWithin_le_nhds (s:={c}ᶜ))
    simp only [sub_self, max_self, mul_zero, zero_pow (by decide : 2 ≠ 0), sub_zero] at b ⊢
    apply b.congr'
    filter_upwards with t
    by_cases le : t ≤ c
    · simp [max_eq_right (sub_nonpos.mpr le)]
    · rw [max_eq_left (sub_nonneg.mpr (le_of_not_ge le))]
      have : t-c ≠ 0 := sub_ne_zero.mpr (ne_of_gt (lt_of_not_ge le))
      field_simp
  · rw [max_eq_left (sub_nonneg.mpr gt.le)]
    have a := ((hasDerivAt_id' x).sub_const c).pow 2
    norm_num at a
    refine a.congr_of_eventuallyEq ?_
    filter_upwards [lt_mem_nhds gt] with y hy
    simp [max_eq_left (sub_nonneg.mpr (le_of_lt hy))]

#print axioms aaSquare
end Pairing.Work.Growth
