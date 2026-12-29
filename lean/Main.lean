import Statements
import Assemble

namespace PrimeAtlas

/-- The two positive limiting functions agree at exactly one point of the strip. -/
theorem limiting_crossing : LimitingCrossing :=
  Atlas.checked_root Atlas.Euler.certified

theorem positive {s : ℝ} (hs : s ∈ Set.Ioo (1/2 : ℝ) 1) :
    0 < C s ∧ 0 < Y s :=
  ⟨Atlas.numerator_pos hs, (Atlas.denom_estimate hs).1⟩

theorem unique_equality :
    ∃! s ∈ Set.Ioo (1/2 : ℝ) 1, C s = Y s := by
  obtain ⟨s,hs,h,uniq⟩ := limiting_crossing
  have hstrip : s ∈ Set.Ioo (1/2 : ℝ) 1 :=
    ⟨lt_trans (by norm_num) hs.1,lt_trans hs.2 (by norm_num)⟩
  refine ⟨s,⟨hstrip,(div_eq_one_iff_eq (positive hstrip).2.ne').mp h⟩,?_⟩
  intro t ht
  exact uniq t ht.1 ((div_eq_one_iff_eq (positive ht.1).2.ne').mpr ht.2)

end PrimeAtlas
