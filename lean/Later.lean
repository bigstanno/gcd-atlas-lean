import Dichotomy
import NFixed

noncomputable section
namespace Pairing.Work.Growth.Dichotomy
open Filter Board Topology

/-- Decay forces a later tie only given an actual observation above one. -/
theorem axLaterTie {n : ℕ} (hn : 4 ≤ n) (hp : ¬ IsPersistent n)
    {a₀ : ℝ} (h₀ : 0 < a₀) (ha : 1 < nScore a₀ n) :
    ∃ a : ℝ, 0 < a ∧ a₀ < a ∧ nScore a n = 1 := by
  obtain ⟨b,hb,h⟩ := ((eventually_gt_atTop a₀).and
    ((axDecay hn hp).eventually (gt_mem_nhds (show (0:ℝ) < 1 by norm_num)))).exists
  obtain ⟨a,⟨al,ar⟩,e⟩ := intermediate_value_Icc' hb.le
    (nScoreContinuous (n:=n) (by omega)).continuousOn (show (1:ℝ) ∈ Set.Icc
    (nScore b n) (nScore a₀ n) from ⟨h.le,ha.le⟩)
  change nScore a n = 1 at e
  exact ⟨a,h₀.trans_le al,lt_of_le_of_ne al (by rintro rfl; linarith),e⟩

#print axioms axLaterTie
end Pairing.Work.Growth.Dichotomy
