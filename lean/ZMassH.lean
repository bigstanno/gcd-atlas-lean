import PIdentity

noncomputable section
namespace Pairing.Work.Growth
open Board Finset
set_option maxHeartbeats 2200000

/-- Full harmonic bound for a single reduced denominator. -/
def zH (d : ℕ) : ℝ := (∑ i ∈ Finset.range (d-1), (1:ℝ)/((i:ℝ)+1))/d

theorem zH_eq (d : ℕ) : zH d = Study03.hterm d := by
  simp [zH, Study03.hterm, Atlas.harmonic, Real.rpow_neg_one, one_div]

theorem zH_nonneg (d : ℕ) : 0 ≤ zH d := by
  unfold zH
  exact div_nonneg (sum_nonneg fun _ _ => by positivity) (by positivity)

#print axioms zH_eq
#print axioms zH_nonneg
end Pairing.Work.Growth
