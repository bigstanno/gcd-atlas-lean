import AFPrefix

noncomputable section
namespace Pairing.Work.Growth
open Finset

/-- Finite summation by parts. Subtract the last weight on the shorter
prefix, leaving a nonnegative multiple of the entire unweighted sum. -/
private theorem afPartial {r : ℕ} (f w : ℕ → ℝ)
    (hprefix : ∀ k ≤ r, 0 ≤ ∑ i ∈ range k, f i)
    (wn : ∀ i < r, 0 ≤ w i)
    (wa : ∀ i j, i < j → j < r → w j ≤ w i) :
    0 ≤ ∑ i ∈ range r, w i * f i := by
  induction r generalizing w with
  | zero => simp
  | succ r ih =>
    have h := ih (fun i => w i - w r) (fun k hk => hprefix k (by omega))
      (fun i hi => sub_nonneg.mpr (wa i r hi (by omega)))
      (fun i j ij jr => sub_le_sub (wa i j ij (by omega)) le_rfl)
    have t := mul_nonneg (wn r (by omega)) (hprefix (r+1) le_rfl)
    refine (add_nonneg h t).trans_eq ?_
    rw [sum_range_succ f,sum_range_succ,mul_add,mul_sum]
    simp_rw [sub_mul]
    rw [sum_sub_distrib]
    ring

/-- The prefix cost bound persists for all nonnegative decreasing weights. -/
theorem afWeight {p : ℕ} (hp : p.Prime) (pg : 3 ≤ p) (w : ℕ → ℝ)
    (wn : ∀ i < 2*p-1, 0 ≤ w i)
    (wa : ∀ i j, i < j → j < 2*p-1 → w j ≤ w i) :
    0 ≤ ∑ i ∈ range (2*p-1), w i * ((5*(p:ℝ)-1)/8 - afCost p i) := by
  refine afPartial (fun i => (5*(p:ℝ)-1)/8 - afCost p i) w ?_ wn wa
  intro k hk
  rw [sum_sub_distrib,sum_const,card_range,nsmul_eq_mul]
  exact sub_nonneg.mpr (afPrefix hp pg hk)

#print axioms afWeight
end Pairing.Work.Growth
