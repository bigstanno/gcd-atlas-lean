import ATLLead
import AQSmall
import APMain
noncomputable section
namespace Pairing.Work.Growth
open Finset Board
set_option maxHeartbeats 2100000
variable {n d e r g : ℕ} {a : ℝ}

variable {c f : ℝ} {K : Finset ℕ}
set_option exponentiation.threshold 700

private theorem atlCover (size : 5000000 ≤ n) (up : n ≤ 10^9)
    (lo : 1/2048 ≤ a) (hi : a ≤ 1/128)
    (power : (n:ℝ)^(2*a) ≤ c) (cp : 0 ≤ c) (small : c ≤ 3/2)
    (fp : 0 ≤ f) (fu : f ≤ 1) (sl : (1-f)*c ≤ 1)
    (test : (5*(1+22*f))*c/5000000+1/1250000 ≤ (7/4)*a^2)
    : 1 < nScore a n := by
  have hn : 4 ≤ n := by omega
  have ha : 0 < a := by linarith
  have au : 2*a < 1 := by linarith
  have rates : (∑ e ∈ n.divisors, anRate e a)+(1-2*a) ≤ 5/2 := by
    linarith only [aqRate hn ha,power,small,ha]
  have ep : 0 ≤ aqErr n a (5/2) := by
    have := ahBOne hn ha
    unfold aqErr
    positivity
  have margin : (1+22*f)*aqErr n a (5/2) < ahLead n a := by
    unfold aqErr
    let l := 5*(1+22*f)
    have lp : 0 ≤ l := by unfold l; positivity
    have sz : (5000000:ℝ) ≤ n := by exact_mod_cast size
    have error : (n:ℝ)^(2*a)*l/n ≤ l*c/5000000 := by
      rw [mul_comm _ l]
      exact (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left power lp)
        (by positivity : (0:ℝ) ≤ n)).trans
        (div_le_div_of_nonneg_left (by positivity) (by norm_num) sz)
    have gap : (l*c/5000000 + 1/1250000)*(1-a)^4 ≤ (2-4*a)*a^2 := by
      have cmp : (7/4)*a^2 ≤ (2-4*a)*a^2 :=
        mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
      refine le_trans (mul_le_of_le_one_right (by positivity) ?_) (test.trans cmp)
      exact pow_le_one₀ (by linarith) (by linarith)
    have g := atlLead size ha (by linarith) (e:=l*c/5000000) (by positivity) lp error gap
    unfold l at g
    linarith only [g]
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
  apply arScoreOfFirst hn ha
  apply lt_of_mul_lt_mul_left _ (show 0 ≤ (1-2*a)^2 * (n:ℝ)^(2*a) by positivity)
  rw [← mul_assoc _ (((n:ℝ)^a)^4),eq]
  linarith only [margin,first,cap]


theorem atlTiny (size : 5000000 ≤ n) (up : n ≤ 10^9)
    (lo : 1/512 ≤ a) (hi : a ≤ 1/128) : 1 < nScore a n := by
  have hn : 4 ≤ n := by omega
  rcases le_total a (1/256) with h|l
  · refine atlCover (c:=6/5) (f:=1/6) size up (by linarith) hi
      (aqPower hn up 128 (by decide) (by norm_num) (by norm_num) ?_) ?_ ?_ ?_ ?_ ?_ ?_
    all_goals norm_num
    · linarith
    · linarith only [pow_le_pow_left₀ (by norm_num) lo 2]
  · refine atlCover (c:=7/5) (f:=3/10) size up (by linarith) hi
      (aqPower hn up 64 (by decide) (by norm_num) (by norm_num) ?_) ?_ ?_ ?_ ?_ ?_ ?_
    all_goals norm_num
    · linarith
    · linarith only [pow_le_pow_left₀ (by norm_num) l 2]

#print axioms atlTiny
end Pairing.Work.Growth
