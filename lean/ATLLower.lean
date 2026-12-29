import ATLTiny
import ASBudget
import ASLow
noncomputable section
namespace Pairing.Work.Growth
open Finset Board
set_option maxHeartbeats 2800000
variable {n p q : ℕ} {a b z : ℝ}

private theorem atlCharge (size : 5000000 ≤ n) (up : n ≤ 10^8)
    (ha : 0 < a) (hi : a ≤ 1/4)
    (rates : (∑ e ∈ n.divisors, anRate e a)+(1-2*a) ≤ 7)
    (margin : 308 * (((n:ℝ)*ahB n a)*(n:ℝ)^(2*a)) < ahLead n a) : 1 < nScore a n := by
  have hn : 4 ≤ n := by omega
  have au : 2*a < 1 := by linarith
  have ep : 0 ≤ aqErr n a 7 := by
    have := ahBOne hn ha
    unfold aqErr
    positivity
  have margin' : 22*aqErr n a 7 < ahLead n a := by
    unfold aqErr
    linarith only [margin]
  have first := aqFirst hn ha au rates (by norm_num)
  have b : aqErr n a 7 < ahLead n a := by linarith only [margin',ep]
  have pos : 0 < afPart (n-1) a 1 := by
    apply pos_of_mul_pos_right _ (show 0 ≤ ahMult n a by unfold ahMult; positivity)
    linarith only [b,first]
  have fee := asBudget hn ha au pos (ep.trans b.le) rates
  have np : (0:ℝ) < n := Nat.cast_pos.mpr (by omega)
  have l : 1+Real.log n ≤ 21 := by
    have lg := Real.log_le_log np (show (n:ℝ) ≤ 10^8 by exact_mod_cast up)
    rw [Real.log_pow] at lg
    push_cast at lg
    linarith only [lg,apEarlyLogTen]
  have cap := fee.trans (mul_le_mul_of_nonneg_left l ep)
  have eq : (1-2*a)^2 * (n:ℝ)^(2*a) * ((n:ℝ)^a)^4 = ahMult n a := by
    rw [ahMult,two_mul a,Real.rpow_add np]
    ring
  apply arScoreOfFirst hn ha
  apply lt_of_mul_lt_mul_left _ (show 0 ≤ (1-2*a)^2 * (n:ℝ)^(2*a) by positivity)
  rw [← mul_assoc _ (((n:ℝ)^a)^4),eq]
  linarith only [margin',first,cap]

private theorem atlBand (size : 5000000 ≤ n) (up : n ≤ 10^8) (lo : b ≤ a) (bp : 0 < b) (hi : a ≤ 1/4)
    (rates : (∑ e ∈ n.divisors, anRate e a)+(1-2*a) ≤ 7)
    (i j : ℕ) (jp : 0 < j) (zp : 0 < z) (lower : z^j ≤ ((5000000:ℝ))^i)
    (t : (i:ℝ)/j ≤ 1-2*a) (test : (308/z+1/1250000)*(1-b)^4 ≤ (2*((i:ℝ)/j))*b^2) : 1 < nScore a n := by
  have ha := bp.trans_le lo
  have np : (0:ℝ) < n := Nat.cast_pos.mpr (by omega)
  have pow : z ≤ (n:ℝ)^(1-2*a) := amRoot (by exact_mod_cast (show 1 ≤ n by omega))
    zp.le i j jp (lower.trans (pow_le_pow_left₀ (by norm_num) (by exact_mod_cast size) i)) t
  apply atlCharge size up ha hi rates
  refine atlLead size ha hi (show 0 ≤ 308/z by positivity) (by norm_num) ?_ ?_
  · rw [div_le_div_iff₀ np zp,mul_right_comm]
    have eq : (n:ℝ)^(2*a)*(n:ℝ)^(1-2*a) = n := by
      rw [← Real.rpow_add np,show 2*a+(1-2*a)=1 by ring,Real.rpow_one]
    linarith only [mul_le_mul_of_nonneg_left pow (by positivity : 0 ≤ (n:ℝ)^(2*a)),eq]
  · exact (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by linarith : 0 ≤ 1-a) (sub_le_sub_left lo 1) 4)
      (by positivity : 0 ≤ 308/z+1/1250000)).trans (test.trans (mul_le_mul (by linarith only [t])
        (pow_le_pow_left₀ bp.le lo 2) (sq_nonneg _) (by linarith)))

theorem atlQuarter (hp : p.Prime) (hq : q.Prime) (pg : 3 ≤ p) (le : p ≤ q)
    (size : 5000000 ≤ 2*(p*q)) (up : 2*(p*q) ≤ 10^8)
    (lo : 1/128 ≤ a) (hi : a ≤ 1/4) : 1 < nScore a (2*(p*q)) := by
  have rates : (∑ e ∈ (2*(p*q)).divisors, anRate e a)+(1-2*a) ≤ 7 :=
    (add_le_add (aoWideRateSum hp hq pg le (by linarith) (by linarith)) (by linarith : 1-2*a ≤ 1)).trans (by norm_num)
  rcases le_total a (1/64) with t|l1
  · exact atlBand size up lo (by norm_num) hi rates 31 32 (by decide)
      (by norm_num : (0:ℝ) < 3000000) (by norm_num) (by push_cast; linarith) (by norm_num)
  rcases le_total a (1/16) with t|l2
  · exact atlBand size up l1 (by norm_num) hi rates 7 8 (by decide)
      (by norm_num : (0:ℝ) < 710000) (by norm_num) (by push_cast; linarith) (by norm_num)
  rcases le_total a (1/8) with t|l3
  · exact atlBand size up l2 (by norm_num) hi rates 3 4 (by decide)
      (by norm_num : (0:ℝ) < 100000) (by norm_num) (by push_cast; linarith) (by norm_num)
  rcases le_total a (3/16) with t|l4
  · exact atlBand size up l3 (by norm_num) hi rates 5 8 (by decide)
      (by norm_num : (0:ℝ) < 15000) (by norm_num) (by push_cast; linarith) (by norm_num)
  rcases le_total a (11/48) with t|l5
  · exact atlBand size up l4 (by norm_num) hi rates 13 24 (by decide)
      (by norm_num : (0:ℝ) < 4100) (by norm_num) (by push_cast; linarith) (by norm_num)
  exact atlBand size up l5 (by norm_num) hi rates 1 2 (by decide)
      (by norm_num : (0:ℝ) < 2200) (by norm_num) (by push_cast; linarith) (by norm_num)

/-- Positive score margin from the covariance cutoff to the start of
the middle band for the new size interval. -/
theorem atlLower (hp : p.Prime) (hq : q.Prime) (pg : 3 ≤ p) (le : p ≤ q)
    (size : 5000000 ≤ 2*(p*q)) (up : 2*(p*q) ≤ 10^7)
    (lo : 1/512 ≤ a) (hi : a ≤ 1/4) : 1 < nScore a (2*(p*q)) := by
  rcases le_total a (1/128) with t|t
  · exact atlTiny size (by omega) lo t
  · exact atlQuarter hp hq pg le size (by omega) t hi

#print axioms atlQuarter
#print axioms atlLower
end Pairing.Work.Growth
