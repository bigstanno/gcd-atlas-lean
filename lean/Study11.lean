import Series
open Set Filter
noncomputable section
namespace Atlas

-- Inputs include the sign of the numerator rates, two convergence identities and explicit enclosures.
theorem repaired_root (f g : Family)
    (rates : ∀ n i, f.rate n i ≤ 0)
    (limC : f.converges numerator) (limY : g.converges denominator)
    (e : Enclosures numerator denominator) (extra : denominator (9/16) ≤ 94) :
    ∃ s ∈ Ioo lo hi, numerator s / denominator s = 1 ∧
      ∀ t ∈ strip, numerator t / denominator t = 1 → t = s := by
  have mono := Family.decreasing limC rates
  have py : ∀ x ∈ strip, 0 < denominator x := fun _ hx => (denom_estimate hx).1
  have cc := Family.convex limC (fun _ hx => numerator_pos hx)
  have cy := Family.convex limY py
  have h : Shape numerator denominator := by
    refine ⟨fun _ hx => numerator_pos hx,py,cc,cy,?_,fun _ hx sm => bridge mono cy e extra hx sm,?_⟩
    · have o : IsOpen strip := isOpen_Ioo
      exact ((cc.continuousOn o).sub (cy.continuousOn o)).mono (by
        intro x hx
        exact ⟨lt_of_lt_of_le (by norm_num [lo] : (1/2:ℝ) < lo) hx.1,
               lt_of_le_of_lt hx.2 (by norm_num [hi] : hi < 1)⟩)
    · intro x hx big
      have hx28 : (28:ℝ)/32 < x := lt_trans (by norm_num) big
      have inc : denominator (27/32) < denominator (28/32) :=
        lt_of_le_of_lt e.e281 (lt_of_lt_of_le (by norm_num) e.e282)
      have pos := Real.log_lt_log (py _ (by norm_num [strip] : (27:ℝ)/32 ∈ strip)) inc
      have sec := cy.slope_mono_adjacent (by norm_num [strip] : (27:ℝ)/32 ∈ strip)
        hx (by norm_num : (27:ℝ)/32 < 28/32) hx28
      have step := lt_of_lt_of_le (div_pos (sub_pos.mpr pos) (by norm_num)) sec
      have higher : denominator (28/32) < denominator x := by
        apply lt_of_not_ge; intro le
        exact (not_le_of_gt step) (div_nonpos_of_nonpos_of_nonneg
          (sub_nonpos.mpr (Real.log_le_log (py _ hx) le)) (sub_nonneg.mpr hx28.le))
      exact lt_of_le_of_lt (mono (by norm_num [strip] : (29:ℝ)/32 ∈ strip) hx big.le)
        (lt_of_le_of_lt e.e270 (lt_of_lt_of_le (by norm_num) e.e282 |>.trans higher))
  obtain ⟨s,hs,eq,uniq⟩ := limit_unique h e
  have ss : s ∈ strip :=
    ⟨lt_trans (by norm_num [lo] : (1/2:ℝ) < lo) hs.1,
     lt_trans hs.2 (by norm_num [hi] : hi < 1)⟩
  exact ⟨s,hs,(div_eq_one_iff_eq (py s ss).ne').2 eq,
    fun t ht g => uniq t ht ((div_eq_one_iff_eq (py t ht).ne').1 g)⟩

#print axioms repaired_root
end Atlas

