import AACriterion
import AAGrid
noncomputable section
namespace Pairing.Work.Growth
open Board Finset Equiv Filter
open scoped Topology
set_option maxHeartbeats 3200000
set_option maxRecDepth 18000

attribute [local irreducible] aaObs aaNull aaEdges aaLegs aaPairs nScore zGap

theorem aaCut18 : ZOneCut 18 := aaCutByTest aaGrid

theorem aaSigns18 :
    aaLin (Real.log 24) < 0 ∧
    (∃ x ∈ Set.Ioo (Real.log 24) (Real.log 128), 0 < aaLin x) ∧
    aaLin (Real.log 16000000) < 0 :=
  aaSignsByTest aaGrid

/-- The full positive axis, including exponents arbitrarily close to zero. -/
theorem aaEighteen :
    ∃ v : ℝ, 1 < v ∧ nScore v 18 = 1 ∧
      (∀ x : ℝ, 0 < x → x < v → 1 < nScore x 18) ∧
      (∀ x : ℝ, v < x → nScore x 18 < 1) ∧
      (∀ x : ℝ, 0 < x → (nScore x 18 = 1 ↔ x = v)) :=
  zPositive (p:=3) (q:=3) (by decide) (by decide) le_rfl le_rfl aaCut18

theorem aaUnique18 : ∃! x : ℝ, 0 < x ∧ nScore x 18 = 1 := by
  obtain ⟨v,hv,root,_,_,only⟩ := aaEighteen
  exact ⟨v,⟨zero_lt_one.trans hv,root⟩,fun x h => (only x h.1).mp h.2⟩

#print axioms aaCut18
#print axioms aaSigns18
#print axioms aaEighteen
#print axioms aaUnique18
end Pairing.Work.Growth
