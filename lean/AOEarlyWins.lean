import AOEarlyGain
import AOEnd
noncomputable section
namespace Pairing.Work.Growth
open Finset
set_option maxHeartbeats 2100000
variable {n d : ℕ} {a : ℝ} {K : Finset ℕ}

private theorem aoEarlyHarm {n : ℕ} (hn : 1 ≤ n) :
    (∑ i ∈ Icc 1 n, (1:ℝ) / i) ≤ 1 + Real.log n := by
  induction n, hn using Nat.le_induction with
  | base => norm_num
  | succ n hn ih =>
    have hp : (0:ℝ) < n := by exact_mod_cast hn
    have hq : 0 < (n:ℝ)+1 := by positivity
    have h := Real.log_le_sub_one_of_pos (div_pos hp hq)
    rw [Real.log_div hp.ne' hq.ne'] at h
    have eq : (n:ℝ)/(n+1) + 1/(n+1) = 1 := by rw [← add_div,div_self hq.ne']
    rw [sum_Icc_succ_top (by omega),Nat.cast_succ]
    linarith only [ih,h,eq]

theorem aoEarlyCost (hn : 4 ≤ n) (hd : d ∈ Icc 2 (n-1)) (card : n.divisors.card ≤ 8)
    (ha : 0 < a) (au : 2*a < 1) (lead : 0 ≤ ahLead n a) :
    (1-2*a)^2 * (n:ℝ)^(2*a) * aoCost n d a ≤ ahErr n a / (d:ℝ) := by
  have dd := (mem_Icc.mp hd).1
  have de := aoEndLe hd
  have dp : 0 < (d:ℝ) := by exact_mod_cast (show 0 < d by omega)
  have g := aoEarlyGain hn (show 1 ≤ aoEnd n d by omega) card ha au lead
  rw [aoEndEq hd] at g
  refine le_trans ?_ (g.trans (div_le_div_of_nonneg_left (ahErrPos hn ha) dp
    (by exact_mod_cast de)))
  unfold aoCost anPrice
  exact mul_le_mul_of_nonneg_left
    (mul_le_of_le_one_left (le_max_right _ _) (sub_le_self _ (by positivity))) (by positivity)

/-- The count-only budget is bounded by the same harmonic error as a block. -/
theorem aoEarlyBudget (hn : 4 ≤ n) (card : n.divisors.card ≤ 8)
    (ha : 0 < a) (au : 2*a < 1) (h : ahCondition n a) (lead : 0 ≤ ahLead n a) :
    (1-2*a)^2 * (n:ℝ)^(2*a) * aoBudget n a ≤ ahErr n a * (1+Real.log n) := by
  have singleton : ({1}:Finset ℕ) ⊆ Icc 1 (n-1) := singleton_subset_iff.mpr
    (mem_Icc.mpr (by omega))
  have val := ahDomOfCondition hn card ha au h singleton (by decide)
  have first : 0 < afPart (n-1) a 1 := by
    simpa [ahNet] using (ahWorst _ _ _).mp val ∅ (empty_subset _)
  have sub : Icc 2 (n-1) ⊆ Icc 1 n := by
    intro d hd
    obtain ⟨l,u⟩ := mem_Icc.mp hd
    exact mem_Icc.mpr (by omega)
  have ep := ahErrPos hn ha
  rw [aoFlat,max_eq_right (neg_nonpos.mpr first.le),mul_zero,zero_add,mul_sum]
  refine (sum_le_sum (fun _ hd => aoEarlyCost hn hd card ha au lead)).trans ?_
  refine (sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => by positivity)).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (aoEarlyHarm (show 1 ≤ n by omega)) ep)
  simp only [mul_sum,← mul_div_assoc,mul_one,le_refl]

theorem aoWinsOfCondition (hn : 4 ≤ n) (card : n.divisors.card ≤ 8)
    (ha : 0 < a) (au : 2*a < 1) (h : ahCondition n a)
    (sub : K ⊆ Icc 1 (n-1)) (one : 1 ∈ K) : aoWins n a K := by
  have bp (d : ℕ) (hd : 1 ≤ d) : 0 ≤ afJ a d / (d:ℝ)^2 :=
    div_nonneg (afJPos ha hd).le (sq_nonneg _)
  have k1 : 1 ≤ ahA K a := by
    have h1 : afJ a 1 = 1 := by simpa using afJSum ha (show 0 < 1 by decide)
    have t := single_le_sum (s:=K) (f:=fun d => afJ a d / (d:ℝ)^2)
      (fun d hd => bp d (mem_Icc.mp (sub hd)).1) one
    simpa [ahA,h1] using t
  have good := ahLeadMargin hn ha au h
  have pos : 0 < ahLead n a := by
    have lp := Real.log_nonneg (show (1:ℝ) ≤ n by exact_mod_cast (show 1 ≤ n by omega))
    have ep := ahErrPos hn ha
    exact lt_of_le_of_lt (by positivity) good
  have budget := aoEarlyBudget hn card ha au h pos.le
  have np : (0:ℝ) < n := Nat.cast_pos.mpr (by omega)
  have eq : (1-2*a)^2 * (n:ℝ)^(2*a) * ((n:ℝ)^a)^4 = ahMult n a := by
    rw [ahMult,two_mul a,Real.rpow_add np]
    ring
  unfold aoWins
  apply lt_of_mul_lt_mul_left _ (show 0 ≤ (1-2*a)^2 * (n:ℝ)^(2*a) by positivity)
  rw [← mul_assoc,eq]
  linarith only [good,budget,mul_le_mul_of_nonneg_right k1 pos.le,ahBundle hn card ha au K sub]

theorem aoEarlyWins (size : 10^10 ≤ n) (card : n.divisors.card ≤ 8)
    (lo : 1/2048 ≤ a) (hi : a ≤ 1/4) (ks : K ⊆ Icc 1 (n-1)) (one : 1 ∈ K) :
    aoWins n a K :=
  aoWinsOfCondition (by omega) card (by linarith) (by linarith) (aoEarly size lo hi) ks one

#print axioms aoWinsOfCondition
#print axioms aoEarlyWins
end Pairing.Work.Growth
