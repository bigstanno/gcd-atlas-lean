import AVLConv
noncomputable section
namespace Pairing.Work.Growth
open Finset Board
set_option maxHeartbeats 2600000
variable {n m d : ℕ} {a b F : ℝ}

/-- Charge each group at its own Jordan rate, including the exact first rate. -/
theorem avlCost (hn : 4 ≤ n) (ha : 0 < a) (au : 2*a < 1)
    (rates : (∑ e ∈ n.divisors, anRate e a)+(1-2*a) ≤ b) (bp : 0 ≤ b)
    (fees : (∑ d ∈ Icc 1 n, anRate d a / (d:ℝ)) ≤ F) (fp : 0 ≤ F)
    (margin : F * aqErr n a b < ahLead n a) : 1 < nScore a n := by
  have ep : 0 ≤ aqErr n a b := by
    have := ahBOne hn ha
    unfold aqErr
    positivity
  have lp : 0 ≤ ahLead n a := (mul_nonneg fp ep).trans margin.le
  have np : (0:ℝ) < n := Nat.cast_pos.mpr (by omega)
  have eq : (1-2*a)^2 * (n:ℝ)^(2*a) * ((n:ℝ)^a)^4 = ahMult n a := by
    rw [ahMult,two_mul a,Real.rpow_add np]
    ring
  have cost (d : ℕ) (hd : d ∈ Icc 2 (n-1)) :
      -(ahMult n a * afPart (n-1) a d) ≤ anRate d a / (d:ℝ) * aqErr n a b := by
    have dp : 1 ≤ d := by have := (mem_Icc.mp hd).1; omega
    have g := aqGain hn dp ha au rates bp lp
    have t := anCompare (n:=n) (r:=(n-1)/d) ha dp le_rfl
      (Nat.gcd_pos_of_pos_left n dp) (one_dvd _)
    have j : 0 ≤ anRate d a := div_nonneg (afJPos ha dp).le (by positivity)
    have z := mul_le_mul_of_nonneg_left
      ((mul_le_mul_of_nonneg_left ((neg_le_neg t).trans (le_max_left _ _))
      (show 0 ≤ (1-2*a)^2 * (n:ℝ)^(2*a) by positivity)).trans g) j
    rw [← eq,mul_assoc,anExact hn dp]
    simp only [div_eq_mul_inv] at z ⊢
    linarith only [z]
  have u : ∑ d ∈ Icc 1 (n-1), anRate d a / (d:ℝ) ≤ F := by
    refine le_trans ?_ fees
    refine sum_le_sum_of_subset_of_nonneg (Icc_subset_Icc le_rfl (Nat.sub_le n 1)) (fun d hd _ => ?_)
    exact div_nonneg (div_nonneg (afJPos ha (mem_Icc.mp hd).1).le (by positivity)) (by positivity)
  have tot := mul_le_mul_of_nonneg_right u ep
  have one : anRate 1 a / (↑(1:ℕ):ℝ) = 1 := by
    have h : afJ a 1 = 1 := by simpa using afJSum ha (by decide : 0 < 1)
    simp [anRate,h]
  have parts : Icc 1 (n-1) = insert 1 (Icc 2 (n-1)) := by
    ext d
    rw [mem_insert,mem_Icc,mem_Icc]
    omega
  rw [parts,sum_insert (by simp),one,add_mul,one_mul,sum_mul] at tot
  have t := sum_le_sum cost
  rw [sum_neg_distrib] at t
  rw [afPositiveIff ha hn,parts,sum_insert (by simp)]
  apply pos_of_mul_pos_right _ (show 0 ≤ ahMult n a by unfold ahMult; positivity)
  rw [mul_add,mul_sum]
  linarith only [t,tot,margin,aqFirst hn ha au rates bp]

#print axioms avlCost
end Pairing.Work.Growth

