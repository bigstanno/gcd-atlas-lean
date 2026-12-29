import AQBudget
import AQSmall
import APMain
noncomputable section
namespace Pairing.Work.Growth
open Finset
set_option maxHeartbeats 2100000
variable {n d e r g : ℕ} {a : ℝ}

variable {c f : ℝ} {K : Finset ℕ}
set_option exponentiation.threshold 700

theorem aqCover (size : 10^8 ≤ n) (up : n ≤ 10^9)
    (lo : 1/2048 ≤ a) (hi : a ≤ 1/128)
    (power : (n:ℝ)^(2*a) ≤ c) (cp : 0 ≤ c) (small : c ≤ 3/2)
    (fp : 0 ≤ f) (fu : f ≤ 1) (sl : (1-f)*c ≤ 1)
    (test : (5*(1+44*f))*c/10^8+1/25000000 ≤ a^2)
    (ks : K ⊆ Icc 1 (n-1)) (one : 1 ∈ K) : aoWins n a K := by
  have hn : 4 ≤ n := by omega
  have ha : 0 < a := by linarith
  have au : 2*a < 1 := by linarith
  have rates : (∑ e ∈ n.divisors, anRate e a)+(1-2*a) ≤ 5/2 := by
    linarith only [aqRate hn ha,power,small,ha]
  have ep : 0 ≤ aqErr n a (5/2) := by
    have := ahBOne hn ha
    unfold aqErr
    positivity
  have margin : (1+44*f)*aqErr n a (5/2) < ahLead n a := by
    unfold aqErr
    linarith only [aqTinyMargin size lo hi power cp (by positivity) test]
  have first := aqFirst hn ha au rates (by norm_num)
  have b : aqErr n a (5/2) < ahLead n a := by
    linarith only [margin,mul_nonneg fp ep]
  have pos : 0 < afPart (n-1) a 1 := by
    apply pos_of_mul_pos_right _ (show 0 ≤ ahMult n a by unfold ahMult; positivity)
    linarith only [b,first]
  have fee := aqBudget hn ha au pos (ep.trans b.le) power small fp fu sl
  have np : (0:ℝ) < n := Nat.cast_pos.mpr (by omega)
  have l : 1+Real.log n ≤ 22 := by
    have lg := Real.log_le_log np (show (n:ℝ) ≤ 10^9 by exact_mod_cast up)
    rw [Real.log_pow] at lg
    push_cast at lg
    linarith only [lg,apEarlyLogTen]
  have cap := fee.trans (mul_le_mul_of_nonneg_left l (mul_nonneg fp ep))
  have eq : (1-2*a)^2 * (n:ℝ)^(2*a) * ((n:ℝ)^a)^4 = ahMult n a := by
    rw [ahMult,two_mul a,Real.rpow_add np]
    ring
  apply aoCover hn ha ks one
  apply lt_of_mul_lt_mul_left _ (show 0 ≤ (1-2*a)^2 * (n:ℝ)^(2*a) by positivity)
  rw [← mul_assoc _ (((n:ℝ)^a)^4),eq]
  linarith only [margin,first,cap]


theorem aqEarlyWins (size : 10^8 ≤ n) (card : n.divisors.card ≤ 8)
    (lo : 1/2048 ≤ a) (hi : a ≤ 1/4) (ks : K ⊆ Icc 1 (n-1)) (one : 1 ∈ K) :
    aoWins n a K := by
  rcases le_total (10^9) n with large|up
  · exact apEarlyWins large card lo hi ks one
  rcases le_total (1/128) a with wide|thin
  · exact aqLow size card wide hi ks one
  have hn : 4 ≤ n := by omega
  rcases le_total a (1/1024) with h|l
  · refine aqCover (c:=21/20) (f:=1/20) size up lo thin
      (aqPower hn up 512 (by decide) (by norm_num) (by norm_num) ?_) ?_ ?_ ?_ ?_ ?_ ?_ ks one
    all_goals norm_num
    · linarith
    · linarith only [pow_le_pow_left₀ (by norm_num) lo 2]
  rcases le_total a (1/512) with h|l'
  · refine aqCover (c:=11/10) (f:=1/10) size up lo thin
      (aqPower hn up 256 (by decide) (by norm_num) (by norm_num) ?_) ?_ ?_ ?_ ?_ ?_ ?_ ks one
    all_goals norm_num
    · linarith
    · linarith only [pow_le_pow_left₀ (by norm_num) l 2]
  · refine aqCover (c:=7/5) (f:=3/10) size up lo thin
      (aqPower hn up 64 (by decide) (by norm_num) (by norm_num) ?_) ?_ ?_ ?_ ?_ ?_ ?_ ks one
    all_goals norm_num
    · linarith
    · linarith only [pow_le_pow_left₀ (by norm_num) l' 2]

#print axioms aqCover
#print axioms aqEarlyWins
end Pairing.Work.Growth
