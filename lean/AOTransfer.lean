import AOClique
import AOCost
noncomputable section
namespace Pairing.Work.Growth
open Finset
set_option maxHeartbeats 2100000
variable {n d p q : ℕ} {a : ℝ} {K : Finset ℕ}

private theorem aoMaskMass (hn : 4 ≤ n) (hd : 1 ≤ d) (a : ℝ) :
    (∑ k ∈ acPairs (n-1), afMask a d k) = anX ((n-1)/d) a / (d:ℝ)^(2*a) := by
  have np : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have dp : (0:ℝ) < d := by exact_mod_cast hd
  have h : ((n:ℝ)^a)^2 * (∑ k ∈ acPairs (n-1), afMask a d k) = ahQ n (ahX n d a) := by
    rw [mul_sum,ahQFin]
    refine sum_congr rfl fun k _ => ?_
    rw [ahXeq,ahXeq,afMaskEq]
    ring
  apply mul_left_cancel₀ (show ((n:ℝ)^a)^2 ≠ 0 by positivity)
  rw [h,anXScale hd,anScale,Real.div_rpow np.le dp.le,two_mul,Real.rpow_add np]
  ring

/-- The contribution of each index to the uncentered old-edge sum is its
Jordan rate times the off-diagonal sum over the corresponding short list. -/
theorem aoOldMass (hn : 4 ≤ n) (ks : K ⊆ Icc 1 (n-1)) (a : ℝ) :
    (∑ k ∈ acPairs (n-1), akWeight K a k) =
      ∑ d ∈ K, anRate d a * anX ((n-1)/d) a := by
  unfold akWeight
  rw [sum_comm]
  refine sum_congr rfl fun d hd => ?_
  rw [← mul_sum,aoMaskMass hn (mem_Icc.mp (ks hd)).1,anRate]
  ring

theorem aoOldBound (hn : 4 ≤ n) (ap : 0 < a) (ks : K ⊆ Icc 1 (n-1)) :
    ∑ k ∈ acPairs (n-1), akWeight K a k ≤
      ∑ d ∈ Icc 1 (n-1), anX ((n-1)/d) a := by
  have pos (d : ℕ) : 0 ≤ anX ((n-1)/d) a :=
    ahQNonneg (by intro i; unfold ahPower; positivity)
  rw [aoOldMass hn ks]
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg ks fun d _ _ => pos d)
  refine sum_le_sum fun d hd => ?_
  have dp := (mem_Icc.mp (ks hd)).1
  have rate : anRate d a ≤ 1 := by
    rw [anRate,div_le_one (by positivity)]
    exact ahJLe dp ap
  exact mul_le_of_le_one_left (pos d) rate

/-- Convert the observed lower bound to the n^(4a) normalization. -/
theorem aoObserved (ks : K ⊆ Icc 1 (2*(p*q)-1)) (hq : q.Prime)
    (one : 1 ∈ K) (inc : q ∈ K) (pg : 3 ≤ p) (le : p ≤ q)
    (size : 10^10 ≤ 2*(p*q)) (lo : 3/8 ≤ a) (hi : a ≤ 1/2) :
    let n := 2*(p*q)
    9*(n:ℝ)*(n:ℝ)^a ≤ ((n:ℝ)^a)^4 *
      ∑ k ∈ acPairs (n-1), akWeight K a k * aeV a k := by
  intro n
  have t : (10:ℝ)^10 ≤ n := by exact_mod_cast size
  have np : (0:ℝ) < n := by linarith
  have u : (n:ℝ)^(1-3*a) ≤ ((n:ℝ)-1)^(1-3*a) :=
    Real.rpow_le_rpow_of_nonpos (by linarith) (by linarith) (by linarith)
  have obs := aoClique ks hq one inc pg le size lo hi
  have b := (mul_le_mul_of_nonneg_left u (by norm_num : (0:ℝ) ≤ 9)).trans obs
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left b (show 0 ≤ ((n:ℝ)^a)^4 by positivity))
  rw [mul_left_comm _ (9:ℝ),← Real.rpow_mul_natCast np.le,← Real.rpow_add np,
    show a*(↑(4:ℕ):ℝ)+(1-3*a)=1+a by push_cast; ring, Real.rpow_add np,Real.rpow_one,mul_assoc]

/-- One charge for the contribution already inside K, another for the entire
count-only budget. This version keeps the common bound as an explicit argument. -/
theorem aoDoubleCharge {B : ℝ} (hn : 4 ≤ n) (ap : 0 < a) (ks : K ⊆ Icc 1 (n-1))
    (center : ahV n a * (∑ d ∈ Icc 1 (n-1), anX ((n-1)/d) a) ≤ B)
    (budget : aoBudget n a ≤ B)
    (win : 2*B < ((n:ℝ)^a)^4 * (∑ k ∈ acPairs (n-1), akWeight K a k * aeV a k)) :
    aoWins n a K := by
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
  change ((n:ℝ)^a)^4 * μ * (∑ k ∈ s, akWeight K a k) ≤ B at cost
  change 2*B < ((n:ℝ)^a)^4 * (∑ k ∈ s, akWeight K a k * aeV a k) at win
  rw [aoWins,eq]
  linarith only [budget,cost,win]

/-- A scalar estimate for the full upper band suffices for every block
containing the all-pairs term and the larger-prime term. -/
theorem aoTransfer (ks : K ⊆ Icc 1 (2*(p*q)-1)) (hq : q.Prime)
    (one : 1 ∈ K) (inc : q ∈ K) (pg : 3 ≤ p) (le : p ≤ q)
    (size : 10^10 ≤ 2*(p*q)) (lo : 2/5 ≤ a) (hi : a ≤ 1/2)
    (win : let n := 2*(p*q)
           2 * aoNull n a < 9*(n:ℝ)*(n:ℝ)^a) :
    aoWins (2*(p*q)) a K := by
  have hn : 4 ≤ 2*(p*q) := by omega
  have ap : 0 < a := by linarith
  exact aoDoubleCharge hn ap ks le_rfl (aoBudgetLe hn ap)
    (win.trans_le (aoObserved ks hq one inc pg le size (by linarith) hi))

#print axioms aoTransfer
#print axioms aoDoubleCharge
#print axioms aoOldMass
#print axioms aoOldBound
#print axioms aoObserved
end Pairing.Work.Growth
