import AQRate
import AQGain
noncomputable section
namespace Pairing.Work.Growth
open Finset
set_option maxHeartbeats 2100000
variable {n d e r g : ℕ} {a : ℝ}

variable {f c : ℝ}

theorem aqBudget (hn : 4 ≤ n) (ha : 0 < a) (au : 2*a < 1)
    (first : 0 < afPart (n-1) a 1) (lead : 0 ≤ ahLead n a)
    (power : (n:ℝ)^(2*a) ≤ c) (small : c ≤ 3/2)
    (fp : 0 ≤ f) (fu : f ≤ 1) (sl : (1-f)*c ≤ 1) :
    ((1-2*a)^2 * (n:ℝ)^(2*a)) * aoBudget n a ≤
      f * aqErr n a (5/2) * (1+Real.log n) := by
  have rates : (∑ e ∈ n.divisors, anRate e a)+(1-2*a) ≤ 5/2 := by
    linarith only [aqRate hn ha,power,small,ha]
  have ep : 0 ≤ aqErr n a (5/2) := by
    have := ahBOne hn ha
    unfold aqErr
    positivity
  have cost (d : ℕ) (hd : d ∈ Icc 2 (n-1)) :
      ((1-2*a)^2 * (n:ℝ)^(2*a)) * aoCost n d a ≤ f * aqErr n a (5/2) / (d:ℝ) := by
    have dd := (mem_Icc.mp hd).1
    have de := aoEndLe hd
    have dp : 0 < (d:ℝ) := by exact_mod_cast (show 0 < d by omega)
    have g := aqGain hn (show 1 ≤ aoEnd n d by omega) ha au rates (by norm_num) lead
    rw [aoEndEq hd] at g
    have epos : 0 < (aoEnd n d:ℝ) := by exact_mod_cast (show 0 < aoEnd n d by omega)
    have ne : aoEnd n d ≤ n := (Nat.div_le_self _ _).trans (Nat.sub_le n 1)
    have pu := (Real.rpow_le_rpow epos.le (show (aoEnd n d:ℝ) ≤ n by exact_mod_cast ne)
      (show 0 ≤ 2*a by positivity)).trans power
    have u : 1-f ≤ 1 / (aoEnd n d:ℝ)^(2*a) := by
      rw [le_div_iff₀ (by positivity)]
      exact (mul_le_mul_of_nonneg_left pu (sub_nonneg.mpr fu)).trans sl
    unfold aoCost anPrice
    rw [mul_left_comm, mul_div_assoc]
    exact mul_le_mul (by linarith only [u])
      (g.trans (div_le_div_of_nonneg_left ep dp (by exact_mod_cast de)))
      (mul_nonneg (by positivity) (le_max_right _ _)) fp
  have sub : Icc 2 (n-1) ⊆ Icc 1 n := by
    intro d hd
    obtain ⟨l,u⟩ := mem_Icc.mp hd
    exact mem_Icc.mpr (by omega)
  rw [aoFlat,max_eq_right (neg_nonpos.mpr first.le),mul_zero,zero_add,mul_sum]
  refine (sum_le_sum cost).trans ?_
  refine (sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => by positivity)).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (aoHarmonic (show 1 ≤ n by omega)) (mul_nonneg fp ep))
  simp only [mul_sum,← mul_div_assoc,mul_one,le_refl]


#print axioms aqBudget
end Pairing.Work.Growth
