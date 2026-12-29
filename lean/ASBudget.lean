import ARMain
import AQGain
noncomputable section
namespace Pairing.Work.Growth
open Finset
set_option maxHeartbeats 2100000
variable {n d e r g : ℕ} {a : ℝ}

variable {f c : ℝ}

theorem asBudget (hn : 4 ≤ n) (ha : 0 < a) (au : 2*a < 1)
    (first : 0 < afPart (n-1) a 1) (lead : 0 ≤ ahLead n a)
    (rates : (∑ e ∈ n.divisors, anRate e a)+(1-2*a) ≤ 7) :
    ((1-2*a)^2 * (n:ℝ)^(2*a)) * aoBudget n a ≤
      aqErr n a 7 * (1+Real.log n) := by
  have ep : 0 ≤ aqErr n a 7 := by
    have := ahBOne hn ha
    unfold aqErr
    positivity
  have cost (d : ℕ) (hd : d ∈ Icc 2 (n-1)) :
      ((1-2*a)^2 * (n:ℝ)^(2*a)) * aoCost n d a ≤ aqErr n a 7 / (d:ℝ) := by
    have dd := (mem_Icc.mp hd).1
    have de := aoEndLe hd
    have dp : 0 < (d:ℝ) := by exact_mod_cast (show 0 < d by omega)
    have g := aqGain hn (show 1 ≤ aoEnd n d by omega) ha au rates (by norm_num) lead
    rw [aoEndEq hd] at g
    unfold aoCost anPrice
    rw [mul_left_comm]
    have epos : 0 < (aoEnd n d:ℝ) := by exact_mod_cast (show 0 < aoEnd n d by omega)
    exact le_trans (mul_le_of_le_one_left (mul_nonneg (by positivity) (le_max_right _ _)) (sub_le_self _ (by positivity)))
      (g.trans (div_le_div_of_nonneg_left ep dp (by exact_mod_cast de)))
  have sub : Icc 2 (n-1) ⊆ Icc 1 n := by
    intro d hd
    obtain ⟨l,u⟩ := mem_Icc.mp hd
    exact mem_Icc.mpr (by omega)
  rw [aoFlat,max_eq_right (neg_nonpos.mpr first.le),mul_zero,zero_add,mul_sum]
  refine (sum_le_sum cost).trans ?_
  refine (sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => by positivity)).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (aoHarmonic (show 1 ≤ n by omega)) ep)
  simp only [mul_sum,← mul_div_assoc,mul_one,le_refl]


#print axioms asBudget
end Pairing.Work.Growth
