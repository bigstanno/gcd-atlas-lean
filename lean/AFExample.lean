import AFTwoQ
import AFThirtyCount
import AEGap
noncomputable section
namespace Pairing.Work.Growth
open Finset Board
set_option maxHeartbeats 2800000
set_option maxRecDepth 16000
attribute [local irreducible] afPart

private theorem afExactV {m : ℕ} (f : Fin m → ℝ) :
    aeAvg (acPairs m) (fun k => f k.1 * f k.2) =
      ((∑ i, f i)^2 - ∑ i, f i^2) / ((m:ℝ)*(m-1)) := by
  have off (i j : Fin m) : Study03.off (fun i j => f i * f j) i j =
      f i * f j - (if i=j then f i ^ 2 else 0) := by
    by_cases h : i=j <;> simp [Study03.off,h,sq]
  rw [aeTotal (fun i j => f i * f j)]
  simp only [Study03.total,off,sum_sub_distrib,sum_ite_eq,mem_univ,ite_true,
      ← mul_sum,← sum_mul]
  ring

/-- Labels 3 and 15 in the q group. Their product falls below the mean. -/
theorem afAdversePair :
    0 < afPart 17 1 3 ∧
    aeV (m:=17) 1 (2,14) = 1/180 ∧ 7/1000 < aeAvg (acPairs 17) (aeV 1) := by
  refine ⟨afQPositive (p:=3) (q:=3) (a:=1) (by decide) (by decide) le_rfl le_rfl
    (by norm_num) le_rfl,?_,?_⟩
  · norm_num [aeV,Study03.kernelValue,Arrival.size]
  · unfold aeV
    rw [afExactV (fun i : Fin 17 => Arrival.kernel 1 i 17),
      Fin.sum_univ_eq_sum_range (fun i => Arrival.kernel 1 i 17),
      Fin.sum_univ_eq_sum_range (fun i => Arrival.kernel 1 i 17 ^ 2)]
    norm_num [sum_range_succ,Study03.kernelValue,Arrival.size]

#print axioms afAdversePair
end Pairing.Work.Growth
