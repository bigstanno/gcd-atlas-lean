import AHEstimate
noncomputable section
namespace Pairing.Work.Growth
open Finset
set_option maxHeartbeats 2700000
variable {n : ℕ} {a : ℝ}

def ahCondition (n : ℕ) (a : ℝ) : Prop :=
    (n:ℝ)^2 * (1-2*a)^2 < ahPop n * (1-a)^4 *
      (1-64*((n:ℝ)^(2*a))*(1+Real.log n)/(n:ℝ))

theorem ahLeadMargin (hn : 4 ≤ n) (ha : 0 < a) (au : 2*a < 1) (h : ahCondition n a) :
    2 * (ahErr n a * (1+Real.log n)) < ahLead n a := by
  let N := (n:ℝ)
  let b := N * ahB n a
  let l := 1 + Real.log N
  have np : 0 < N := Nat.cast_pos.mpr (by omega)
  have bn : N ≤ b := le_mul_of_one_le_right np.le (ahBOne hn ha)
  have bp := np.trans_le bn
  have lp : 0 ≤ l := add_nonneg zero_le_one (Real.log_nonneg
    (by unfold N; exact_mod_cast (show 1 ≤ n by omega)))
  have ua : 0 < 1-a := by linarith
  have mp := ahPopPos hn
  have v : ahV n a * ahPop n * (1-a)^2 ≤ b^2 := by
    rw [ahV,div_mul_cancel₀ _ mp.ne',mul_comm]
    exact ahVHi hn ha au
  have h1 : (1-2*a)^2 * ahV n a * (N^2 / (1-a)^2) <
      b^2 * (1 - 64*N^(2*a)*l/N) := by
    apply lt_of_mul_lt_mul_right _ (show 0 ≤ ahPop n * (1-a)^4 by positivity)
    have h2 := mul_le_mul_of_nonneg_right v (show 0 ≤ N^2 * (1-2*a)^2 by positivity)
    have h3 : N^2 * (1-2*a)^2 < ahPop n * (1-a)^4 * (1-64*N^(2*a)*l/N) := h
    calc
      _ = ahV n a * ahPop n * (1-a)^2 * (N^2 * (1-2*a)^2) := by field_simp
      _ ≤ _ := h2
      _ < _ := by linarith only [mul_lt_mul_of_pos_left h3 (pow_pos bp 2)]
  have h4 : 2 * (32*b*N^(2*a)*l) ≤ b^2 * (64*N^(2*a)*l/N) := by
    rw [← mul_div_assoc,le_div_iff₀ np]
    linarith only [mul_le_mul_of_nonneg_right bn
      (show 0 ≤ 64*b*N^(2*a)*l by positivity)]
  change 2 * (32*b*N^(2*a)*l) < b^2 - (1-2*a)^2 * ahV n a * (N^2 / (1-a)^2)
  linarith only [h1,h4]

theorem ahDomOfCondition (hn : 4 ≤ n) (card : n.divisors.card ≤ 8)
    (ha : 0 < a) (au : 2*a < 1) (h : ahCondition n a)
    {K : Finset ℕ} (sub : K ⊆ Icc 1 (n-1)) (one : 1 ∈ K) :
    ahDom n a K := by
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
  rw [ahWorst]
  intro S ss
  have s0 : 0 ≤ ahA S a := sum_nonneg (fun d hd => bp d (mem_Icc.mp (ss hd)).1)
  have full : 1 ≤ ahA K a + ahA S a := by linarith only [k1,s0]
  apply lt_of_mul_lt_mul_left _ (show 0 ≤ ahMult n a by unfold ahMult; positivity)
  linarith only [good, mul_le_mul_of_nonneg_right full pos.le,
    ahBundle hn card ha au K sub,ahBundle hn card ha au S ss]

#print axioms ahDomOfCondition
end Pairing.Work.Growth
