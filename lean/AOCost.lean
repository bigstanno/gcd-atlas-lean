import AOTop
noncomputable section
namespace Pairing.Work.Growth
open Finset
set_option maxHeartbeats 2100000
variable {n d e r g : ℕ} {a : ℝ}

def aoNull (n : ℕ) (a : ℝ) := ahV n a * ∑ d ∈ Icc 1 (n-1), anX ((n-1)/d) a

theorem aoGainLe (hn : 4 ≤ n) (r g d : ℕ) (a : ℝ) :
    max (-anGain n r g d a) 0 ≤ ahV n a * anX r a := by
  apply max_le
  · rw [anGain,neg_sub]
    exact sub_le_self _ (mul_nonneg (by unfold anScale; positivity) (ahQNonneg (anLinePos n g a)))
  · exact mul_nonneg (ahVPos hn a) (ahQNonneg (by intro i; unfold ahPower; positivity))

theorem aoCostLe (hn : 4 ≤ n) (d : ℕ) (a : ℝ) :
    aoCost n d a ≤ ahV n a * anX ((n-1)/d) a := by
  rw [aoCost,anPrice]
  exact (mul_le_of_le_one_left (le_max_right _ _) (sub_le_self _ (by positivity))).trans
    (aoGainLe hn _ _ _ _)

theorem aoBudgetLe (hn : 4 ≤ n) (ap : 0 < a) : aoBudget n a ≤ aoNull n a := by
  have sp : Icc 1 (n-1) = insert 1 (Icc 2 (n-1)) := by
    ext d
    rw [mem_insert,mem_Icc,mem_Icc]
    omega
  have one : afJ a 1 = 1 := by simpa using afJSum ap (show 0 < 1 by decide)
  rw [aoFlat,aoNull,sp,sum_insert (by simp),mul_add,mul_sum]
  refine add_le_add ?_ (sum_le_sum fun i _ => aoCostLe hn i a)
  rw [mul_max_of_nonneg _ _ (by positivity),mul_neg,mul_zero,anExact hn (d:=1) le_rfl,
    anRate,one,Nat.cast_one,Real.one_rpow,div_one,one_mul]
  exact aoGainLe hn _ _ _ _

#print axioms aoBudgetLe
end Pairing.Work.Growth
