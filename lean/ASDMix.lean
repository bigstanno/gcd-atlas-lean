import ASDRate
noncomputable section
namespace Pairing.Work.Growth
open Finset
set_option maxHeartbeats 2200000
variable {n d k : ℕ} {a : ℝ}

/-- Restrict the Jordan expansion to a divisor k of n. The other progressions
are nonnegative even when their integral lower estimate is negative. -/
private theorem asdPartial (hn : 4 ≤ n) (hd : 1 ≤ d) (hk : k ∣ n)
    (ha : 0 < a) (au : 2*a < 1) :
    (n:ℝ)*ahB k a - (∑ e ∈ k.divisors, anRate e a)*(n:ℝ)^(2*a)*(d:ℝ)^(1-2*a) ≤
      (d:ℝ)*(1-2*a) * (∑ i ∈ range (n-1), aoThin n d a i) := by
  have sub : k.divisors ⊆ n.divisors := by
    intro e he
    exact Nat.mem_divisors.mpr ⟨(Nat.mem_divisors.mp he).1.trans hk,by omega⟩
  unfold ahB
  simp only [aoThinExpand hn hd ha]
  rw [sum_comm]
  simp only [← mul_sum]
  rw [mul_sum, sum_mul, sum_mul, ← sum_sub_distrib,mul_sum]
  refine le_trans (b := ∑ e ∈ k.divisors,
    (d:ℝ)*(1-2*a) * (afJ a e * ahLine n (d*e) (2*a))) ?_ ?_
  · exact sum_le_sum fun _ he => anlEach hn hd (Nat.pos_of_mem_divisors he) ha au
  · apply sum_le_sum_of_subset_of_nonneg sub
    intro e he _
    refine mul_nonneg (mul_nonneg (Nat.cast_nonneg d) (sub_nonneg.mpr au.le))
      (mul_nonneg (afJPos ha (Nat.pos_of_mem_divisors he)).le ?_)
    unfold ahLine ahPower
    exact sum_nonneg fun i _ => by split <;> positivity

/-- A convex combination of the estimates for all progressions and for
the divisors of k. This discounts the endpoint cost outside k by w.
In either estimate deleting one label costs at most the largest weight. -/
theorem asdMix {w R : ℝ} (hn : 4 ≤ n) (hd : 1 ≤ d) (hk : k ∣ n)
    (ha : 0 < a) (au : 2*a < 1) (wp : 0 ≤ w) (wu : w ≤ 1)
    (full : (∑ e ∈ n.divisors, anRate e a) ≤ 4*R)
    (pair : (∑ e ∈ k.divisors, anRate e a) ≤ R) (j : ℕ) :
    w*((n:ℝ)*ahB n a) + (1-w)*ahB k a*(n:ℝ) -
      ((1+3*w)*R+(1-2*a))*((n:ℝ)^(2*a)*(d:ℝ)^(1-2*a)) ≤
        (d:ℝ)*(1-2*a) * (∑ i ∈ range (n-1), if i=j then (0:ℝ) else aoThin n d a i) := by
  have dp : (0:ℝ) < d := by exact_mod_cast hd
  have cost : (d:ℝ)*((n:ℝ)/d)^(2*a) = (n:ℝ)^(2*a) * (d:ℝ)^(1-2*a) := by
    rw [Real.div_rpow (by positivity) dp.le,Real.rpow_sub dp,Real.rpow_one]
    ring
  have hs : 0 ≤ (n:ℝ)^(2*a) * (d:ℝ)^(1-2*a) := by positivity
  have ws := sub_nonneg.mpr wu
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (aoThinDelete n hd ha j)
    (mul_nonneg dp.le (sub_nonneg.mpr au.le)))
  linarith only [mul_le_mul_of_nonneg_left (aoThinWhole hn hd ha au) wp,
    mul_le_mul_of_nonneg_left (asdPartial hn hd hk ha au) ws,
    mul_le_mul_of_nonneg_right full (mul_nonneg wp hs),
    mul_le_mul_of_nonneg_right pair (mul_nonneg ws hs),congrArg (fun t => (1-2*a)*t) cost]

#print axioms asdMix
end Pairing.Work.Growth
