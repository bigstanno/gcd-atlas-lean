import ACValley
import ACLog

noncomputable section
namespace Pairing.Work.Growth
open Equiv Finset
set_option maxHeartbeats 2200000
set_option maxRecDepth 14000
attribute [local irreducible] aaG aaLin zGap aaObs aaNull aaPairs zAtom

/-- Differentiate the exact squared-hinge table equality. At a knot both
functions have derivatives by the squared-hinge argument in aaSquare. -/
theorem acLin (x : ℝ) : 68 * aaG 17 x = aaLin x := by
  have h := (aaGapSlope 18 x).const_mul (68:ℝ)
  change HasDerivAt (fun t => 68 * zGap 18 (-t)) (68 * (2*aaG 17 x)) x at h
  rw [show (fun t => 68 * zGap 18 (-t)) = aaDiff aaObs aaNull from funext aaTable] at h
  linarith only [h.unique (aaSlope x)]

private theorem acOrdPair {i j : Fin 17} (h : j < i) : (i,j) ∈ aaPairs := by
  unfold aaPairs
  apply List.mem_flatMap.mpr
  refine ⟨i,by simp,List.mem_map.mpr ⟨j,?_,rfl⟩⟩
  exact List.mem_filter.mpr ⟨by simp,decide_eq_true h⟩

private theorem acDenObs {i j : Fin 17} (h : i ≠ j) : acDen 17 i j i j ∈ aaObs := by
  unfold aaObs
  rcases lt_or_gt_of_ne h with lt|gt
  · refine List.mem_map.mpr ⟨(j,i),acOrdPair lt,?_⟩
    change aaDen j i * (aaDen j 17 * aaDen i 17) =
      aaDen i j * (aaDen i 17 * aaDen j 17)
    rw [mul_comm (aaDen j 17)]
    congr 1
    unfold aaDen
    rw [Nat.gcd_comm,Nat.mul_comm]
  · exact List.mem_map.mpr ⟨(i,j),acOrdPair gt,rfl⟩

/-- Every observed knot at 18 is tested by the 136-entry unordered list. -/
theorem acObs18 {x : ℝ} (h : x ∈ acObsSet 17) :
    ∃ d ∈ aaObs, x = Real.log (d:ℝ) := by
  obtain ⟨i,j,ij,rfl⟩ := acObsMem.mp h
  exact ⟨_,acDenObs ij,acAtomLog 1 i j⟩

#print axioms acLin
#print axioms acObs18
end Pairing.Work.Growth
