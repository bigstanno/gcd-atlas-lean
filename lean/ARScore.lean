import AQMain
import APTransfer
noncomputable section
namespace Pairing.Work.Growth
open Finset
set_option maxHeartbeats 2100000
variable {n d e r g : ℕ} {a : ℝ}

open Board

/-- For the full edge set, subtract just its own centered cost. -/
theorem arScoreOfNull (hn : 4 ≤ n) (ap : 0 < a)
    (win : aoNull n a < ((n:ℝ)^a)^4 * ∑ k ∈ acPairs (n-1),
      akWeight (Icc 1 (n-1)) a k * aeV a k) : 1 < nScore a n := by
  let K := Icc 1 (n-1)
  have ks : K ⊆ Icc 1 (n-1) := Subset.rfl
  have center : ahV n a * (∑ d ∈ Icc 1 (n-1), anX ((n-1)/d) a) ≤ aoNull n a := le_rfl
  let s := acPairs (n-1)
  let μ := aeAvg s (aeV a)
  have eq : ahNet n a K =
      (∑ k ∈ s, akWeight K a k * aeV a k) - (∑ k ∈ s, akWeight K a k)*μ := by
    rw [sum_mul,← sum_sub_distrib]
    simp only [← mul_sub]
    unfold μ s
    simp only [ahNet,afPart,akWeight,sum_mul,mul_sum,mul_assoc]
    exact sum_comm
  have cost := (mul_le_mul_of_nonneg_left (aoOldBound hn ap ks) (ahVPos hn a)).trans center
  rw [ahVscale hn] at cost
  change ((n:ℝ)^a)^4 * μ * (∑ k ∈ s, akWeight K a k) ≤ aoNull n a at cost
  change aoNull n a < ((n:ℝ)^a)^4 * (∑ k ∈ s, akWeight K a k * aeV a k) at win
  rw [afPositiveIff ap hn]
  change 0 < ahNet n a K
  rw [eq]
  apply pos_of_mul_pos_right _ (show 0 ≤ ((n:ℝ)^a)^4 by positivity)
  linarith only [cost,win]

theorem arScoreOfFirst (hn : 4 ≤ n) (ap : 0 < a)
    (win : aoBudget n a < ((n:ℝ)^a)^4 * afPart (n-1) a 1) : 1 < nScore a n := by
  have sub : ({1}:Finset ℕ) ⊆ Icc 1 (n-1) :=
    singleton_subset_iff.mpr (mem_Icc.mpr (by omega))
  apply ahToScore hn ap sub
  apply aoDominates hn ap
  simpa [aoWins,ahNet] using win

#print axioms arScoreOfNull
#print axioms arScoreOfFirst
end Pairing.Work.Growth
