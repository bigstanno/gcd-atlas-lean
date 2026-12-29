import APEarly
noncomputable section
namespace Pairing.Work.Growth
open Finset
set_option maxHeartbeats 2100000
variable {n d : ℕ} {a : ℝ} {K : Finset ℕ}

private theorem apEarlyHarm {n : ℕ} (hn : 1 ≤ n) :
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

theorem apEarlyCost (hn : 4 ≤ n) (hd : d ∈ Icc 2 (n-1)) (card : n.divisors.card ≤ 8)
    (ha : 0 < a) (au : 2*a < 1) (lead : 0 ≤ ahLead n a)
    (power : (n:ℝ)^(2*a) ≤ 11/10) :
    (10*((1-2*a)^2 * (n:ℝ)^(2*a))) * aoCost n d a ≤ ahErr n a / (d:ℝ) := by
  have dd := (mem_Icc.mp hd).1
  have de := aoEndLe hd
  have dp : 0 < (d:ℝ) := by exact_mod_cast (show 0 < d by omega)
  have g := aoEarlyGain hn (show 1 ≤ aoEnd n d by omega) card ha au lead
  rw [aoEndEq hd] at g
  have ep : 0 < (aoEnd n d:ℝ) := by exact_mod_cast (show 0 < aoEnd n d by omega)
  have ne : aoEnd n d ≤ n := (Nat.div_le_self _ _).trans (Nat.sub_le n 1)
  have pu := (Real.rpow_le_rpow ep.le (show (aoEnd n d:ℝ) ≤ n by exact_mod_cast ne)
    (show 0 ≤ 2*a by positivity)).trans power
  have u : (9:ℝ)/10 ≤ 1 / (aoEnd n d:ℝ)^(2*a) := by
    rw [le_div_iff₀ (by positivity)]
    linarith only [pu]
  refine le_trans ?_ (g.trans (div_le_div_of_nonneg_left (ahErrPos hn ha) dp
    (by exact_mod_cast de)))
  unfold aoCost anPrice
  rw [mul_comm (10:ℝ),mul_assoc,← mul_assoc (10:ℝ)]
  exact mul_le_mul_of_nonneg_left
    (mul_le_of_le_one_left (le_max_right _ _) (by linarith only [u])) (by positivity)

theorem apEarlyBudget (hn : 4 ≤ n) (card : n.divisors.card ≤ 8)
    (ha : 0 < a) (au : 2*a < 1) (first : 0 < afPart (n-1) a 1)
    (lead : 0 ≤ ahLead n a) (power : (n:ℝ)^(2*a) ≤ 11/10) :
    (10*((1-2*a)^2 * (n:ℝ)^(2*a))) * aoBudget n a ≤ ahErr n a * (1+Real.log n) := by
  have sub : Icc 2 (n-1) ⊆ Icc 1 n := by
    intro d hd
    obtain ⟨l,u⟩ := mem_Icc.mp hd
    exact mem_Icc.mpr (by omega)
  have ep := ahErrPos hn ha
  rw [aoFlat,max_eq_right (neg_nonpos.mpr first.le),mul_zero,zero_add,mul_sum]
  refine (sum_le_sum (fun _ hd => apEarlyCost hn hd card ha au lead power)).trans ?_
  refine (sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => by positivity)).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (apEarlyHarm (show 1 ≤ n by omega)) ep)
  simp only [mul_sum,← mul_div_assoc,mul_one,le_refl]

theorem apEarlyNarrow (size : 10^9 ≤ n) (up : n ≤ 10^10) (card : n.divisors.card ≤ 8)
    (lo : 1/2048 ≤ a) (hi : a ≤ 1/512) :
    2 * aoBudget n a < ((n:ℝ)^a)^4 * afPart (n-1) a 1 := by
  have hn : 4 ≤ n := by omega
  have ha : 0 < a := by linarith
  have au : 2*a < 1 := by linarith
  have power := apSmallPower hn up hi
  have margin := apMargin size lo hi power
  have ep := ahErrPos hn ha
  have lead : 0 ≤ ahLead n a := by linarith only [margin,ep]
  have h1 : afJ a 1 = 1 := by simpa using afJSum ha (show 0 < 1 by decide)
  have first : ahLead n a - ahErr n a ≤ ahMult n a * afPart (n-1) a 1 := by
    simpa [h1] using ahIndividual hn (show 1 ≤ 1 by decide) card ha au
  have pos : 0 < afPart (n-1) a 1 := by
    apply pos_of_mul_pos_right _ (show 0 ≤ ahMult n a by unfold ahMult; positivity)
    linarith only [margin,first,ep]
  have fee := apEarlyBudget hn card ha au pos lead power
  have np : (0:ℝ) < n := Nat.cast_pos.mpr (by omega)
  have l : 1+Real.log n ≤ 25 := by
    have lg := Real.log_le_log np (show (n:ℝ) ≤ 10^10 by exact_mod_cast up)
    rw [Real.log_pow] at lg
    push_cast at lg
    linarith only [lg,apEarlyLogTen]
  have cap := fee.trans (mul_le_mul_of_nonneg_left l ep)
  have eq : (1-2*a)^2 * (n:ℝ)^(2*a) * ((n:ℝ)^a)^4 = ahMult n a := by
    rw [ahMult,two_mul a,Real.rpow_add np]
    ring
  apply lt_of_mul_lt_mul_left _ (show 0 ≤ (1-2*a)^2 * (n:ℝ)^(2*a) by positivity)
  rw [← mul_assoc _ (((n:ℝ)^a)^4),eq]
  linarith only [margin,first,cap]

theorem apEarlyWins (size : 10^9 ≤ n) (card : n.divisors.card ≤ 8)
    (lo : 1/2048 ≤ a) (hi : a ≤ 1/4) (ks : K ⊆ Icc 1 (n-1)) (one : 1 ∈ K) :
    aoWins n a K := by
  rcases le_total (10^10) n with large|up
  · exact aoEarlyWins large card lo hi ks one
  rcases le_total (1/512) a with wide|thin
  · exact aoWinsOfCondition (by omega) card (by linarith) (by linarith)
      (apEarly size wide hi) ks one
  exact aoCover (by omega) (by linarith) ks one (apEarlyNarrow size up card lo thin)

#print axioms apEarlyNarrow
#print axioms apEarlyWins
end Pairing.Work.Growth
