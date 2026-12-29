import AUDMass

noncomputable section
namespace Pairing.Work.Growth
open Finset Board
set_option maxHeartbeats 900000
variable {q : ℕ}

/-- Both disjoint parts have mass at least 1/2 even before an upper
bound on the total is used. The middle term includes the mixed pairs. -/
theorem audSplit (hq : 5 ≤ q) :
    let O := aufOrdinary q (1/3)
    let C := atObs 6 (1/3)
    let R := aufRetained q (1/3)
    1/2 ≤ O ∧ 1/2 ≤ C ∧ C ≤ R ∧ O+R = atObs (6*q) (1/3) := by
  have sub : aufPairs q ⊆ acPairs (6*q-1) := filter_subset _ _
  exact ⟨audOrdinary hq,audCopy,audRetained (by omega) _,sum_sdiff sub⟩

/-- A common interior interval for the copy, the retained mass and
the ordinary pairs. The upper bound on the total is the only extra input. -/
theorem audShares (hq : 5 ≤ q) (cap : atObs (6*q) (1/3) ≤ 18432) :
    let S := atObs (6*q) (1/3)
    let I := Set.Icc (1/36864:ℝ) (1-1/36864)
    atObs 6 (1/3) / S ∈ I ∧
      aufRetained q (1/3) / S ∈ I ∧
      aufOrdinary q (1/3) / S ∈ I := by
  intro S I
  obtain ⟨o,c,b,eq⟩ := audSplit hq
  have sp : 0 < S := by unfold S; linarith only [o,c,b,eq]
  have inside {x : ℝ} (lo : 1/2 ≤ x) (hi : x + 1/2 ≤ S) : x / S ∈ I := by
    have u : S ≤ 18432 := cap
    exact ⟨(le_div_iff₀ sp).mpr (by linarith only [lo,u]),
      (div_le_iff₀ sp).mpr (by linarith only [hi,u])⟩
  refine ⟨inside c ?_,inside (c.trans b) ?_,inside o ?_⟩
  all_goals unfold S; linarith only [o,c,b,eq]

#print axioms audSplit
#print axioms audShares
end Pairing.Work.Growth
