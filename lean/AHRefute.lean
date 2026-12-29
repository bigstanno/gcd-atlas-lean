import AHCriteria
import AHProof
import AHLine

noncomputable section
namespace Pairing.Work.Growth
open Finset
set_option maxHeartbeats 2000000
set_option maxRecDepth 12000
attribute [local irreducible] afPart

/-- The part of the loss from indices that do not divide the new label. -/
def ahExternalLoss (n : ℕ) (a : ℝ) : ℝ :=
  ∑ d ∈ (Icc 1 (n-1)).filter (fun d => ¬ d ∣ n), max (-afPart (n-1) a d) 0

private theorem ahTests :
    ahNet 102 (15/16) {1} + ahNet 102 (15/16) {5,7} < 0 ∧
    ahNet 102 (15/16) {1,2} + ahNet 102 (15/16) {5,7,11} < 0 := by
  unfold ahNet
  rw [sum_singleton,sum_insert (by decide),sum_singleton,sum_insert (by decide),
    sum_singleton,sum_insert (by decide),sum_insert (by decide),sum_singleton]
  simpa only [add_assoc] using And.intro ahFailure.2 ahFailure.1

/-- Neither block can dominate all losses in the remaining exponent interval. -/
theorem ahRefute :
    1/2048 < (15/16:ℝ) ∧ (15/16:ℝ) < aeCut 17 ∧
    ¬ ahDom 102 (15/16) {1} ∧ ¬ ahDom 102 (15/16) {1,2} := by
  refine ⟨by norm_num,by norm_num [aeCut],?_,?_⟩
  · intro h
    exact ahTests.1.not_ge ((ahWorst _ _ _).mp h {5,7} (by decide)).le
  · intro h
    exact ahTests.2.not_ge ((ahWorst _ _ _).mp h {5,7,11} (by decide)).le

private theorem ahExternalBound {n : ℕ} {a : ℝ} {S K : Finset ℕ}
    (hs : S ⊆ (Icc 1 (n-1)).filter (fun d => ¬ d ∣ n))
    (h : ahNet n a K + ahNet n a S < 0) :
    ahNet n a K < ahExternalLoss n a := by
  have t : -ahNet n a S ≤ ahExternalLoss n a := by
    rw [ahNet,← sum_neg_distrib]
    exact (sum_le_sum (s:=S) (fun d _ => le_max_left (-afPart (n-1) a d) 0)).trans
      (sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => le_max_right _ _))
  linarith only [h,t]

/-- Even if all losses at divisors of 102 are ignored, both proposed blocks
are strictly smaller than the losses that remain. -/
theorem ahRefuteOutside :
    ahNet 102 (15/16) {1} < ahExternalLoss 102 (15/16) ∧
    ahNet 102 (15/16) {1,2} < ahExternalLoss 102 (15/16) :=
  ⟨ahExternalBound (by decide) ahTests.1, ahExternalBound (by decide) ahTests.2⟩

#print axioms ahRefute
#print axioms ahRefuteOutside
end Pairing.Work.Growth
