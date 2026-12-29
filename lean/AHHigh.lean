import AHHighBound
noncomputable section
namespace Pairing.Work.Growth
open Finset Filter
set_option maxHeartbeats 1600000

private theorem ahHighLogTen : Real.log 10 ≤ 5/2 := by
  have e : (27:ℝ)/10 ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have t : (10:ℝ)^2 ≤ (Real.exp 1)^5 :=
    le_trans (by norm_num : (10:ℝ)^2 ≤ (27/10:ℝ)^5) (pow_le_pow_left₀ (by norm_num) e 5)
  have l := Real.log_le_log (by norm_num) t
  rw [Real.log_pow,Real.log_pow,Real.log_exp] at l
  push_cast at l
  linarith only [l]

/-- Explicit sufficient size, with no claim of sharpness. Use the log
tangent at x^(1/5) = 10^6 to avoid a qualitative limiting argument. -/
theorem ahHighLarge {x : ℝ} (big : 10^29 ≤ x) :
    8192*(1+Real.log x) < x^(1/5:ℝ) := by
  have px : 0 < x := lt_of_lt_of_le (by norm_num) big
  have lo : 620000 ≤ x^(1/5:ℝ) := by
    apply (pow_le_pow_iff_left₀ (by norm_num : (0:ℝ) ≤ 620000)
      (by positivity : 0 ≤ x^(1/5:ℝ)) (by decide : (5:ℕ) ≠ 0)).mp
    rw [← Real.rpow_mul_natCast px.le,show (1/5:ℝ)*(↑(5:ℕ):ℝ) = 1 by norm_num,
      Real.rpow_one]
    exact le_trans (by norm_num : (620000:ℝ)^5 ≤ 10^29) big
  have t := Real.log_le_sub_one_of_pos (by positivity : 0 < x^(1/5:ℝ)/10^6)
  rw [Real.log_div (by positivity) (by positivity),Real.log_rpow px,Real.log_pow] at t
  push_cast at t
  linarith only [t,lo,ahHighLogTen]

theorem ahHighExplicit {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (pg : 3 ≤ p) (le : p ≤ q) (big : 10^29 ≤ 2*(p*q)-1)
    {a : ℝ} (la : 9/20 ≤ a) (ua : a ≤ 1/2) :
    let n := 2*(p*q)
    let s := acPairs (n-1)
    2 * (∑ k ∈ s, aeW a k) * aeAvg s (aeV a) < ∑ k ∈ s, ahShared n a k * aeV a k :=
  ahHighOfLog hp hq pg le la ua (ahHighLarge (by exact_mod_cast big))

/-- Uniform dominance of the shared contribution on the closed upper strip. -/
theorem ahHigh : ∀ᶠ q : ℕ in Filter.atTop, ∀ p : ℕ, Nat.Prime p → Nat.Prime q →
    3 ≤ p → p ≤ q → ∀ a : ℝ, 9/20 ≤ a → a ≤ 1/2 →
    let n := 2*(p*q)
    let s := acPairs (n-1)
    2 * (∑ k ∈ s, aeW a k) * aeAvg s (aeV a) < ∑ k ∈ s, ahShared n a k * aeV a k := by
  filter_upwards [eventually_ge_atTop (10^29 : ℕ)] with q qg
  intro p hp hq pg le a la ua
  have := Nat.le_mul_of_pos_left q hp.pos
  exact ahHighExplicit hp hq pg le (by omega) la ua

#print axioms ahHighLarge
#print axioms ahHighExplicit
#print axioms ahHigh
end Pairing.Work.Growth
