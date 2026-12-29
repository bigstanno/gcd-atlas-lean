import AOThinLine

noncomputable section
namespace Pairing.Work.Growth
open Finset
set_option maxHeartbeats 1900000
variable {n d : ℕ} {a : ℝ}

theorem aoThinWhole (hn : 4 ≤ n) (hd : 1 ≤ d) (ha : 0 < a) (au : 2*a < 1) :
    (n:ℝ)*ahB n a - (∑ e ∈ n.divisors, anRate e a)*(n:ℝ)^(2*a)*(d:ℝ)^(1-2*a) ≤
      (d:ℝ)*(1-2*a) * (∑ i ∈ range (n-1), aoThin n d a i) := by
  unfold ahB
  simp only [aoThinExpand hn hd ha]
  rw [sum_comm]
  simp only [← mul_sum]
  rw [mul_sum, sum_mul, sum_mul, ← sum_sub_distrib,mul_sum]
  refine sum_le_sum fun e he => anlEach hn hd ?_ ha au
  exact Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp he).1 (by omega)

theorem aoThinDelete (n : ℕ) (hd : 1 ≤ d) (ha : 0 < a) (j : ℕ) :
    (∑ i ∈ range (n-1), aoThin n d a i) - ((n:ℝ)/d)^(2*a) ≤
      ∑ i ∈ range (n-1), if i=j then (0:ℝ) else aoThin n d a i := by
  have h : ∑ i ∈ range (n-1), aoThin n d a i ≤
      ∑ i ∈ range (n-1), ((if i=j then ((n:ℝ)/d)^(2*a) else 0) +
        (if i=j then 0 else aoThin n d a i)) := by
    refine sum_le_sum fun i _ => ?_
    by_cases h : i = j
    · simpa only [ite_eq_left h,add_zero,anScale] using (aoThinPoint (n:=n) hd ha i).2
    · simp only [ite_eq_right h,zero_add,le_refl]
  rw [sum_add_distrib,sum_ite_eq'] at h
  split at h
  · linarith only [h]
  · linarith only [h,show 0 ≤ ((n:ℝ)/d)^(2*a) by positivity]

/-- Charge each arithmetic progression at its Jordan rate. Deleting one
label after aggregation costs at most one copy of the maximal weight. -/
theorem aoThinSharp {n d : ℕ} (hn : 4 ≤ n) (hd : 1 ≤ d) {a : ℝ} (ha : 0 < a)
    (au : 2*a < 1) (j : ℕ) :
    (n:ℝ)*ahB n a - ((∑ e ∈ n.divisors, anRate e a)+(1-2*a))*(n:ℝ)^(2*a)*(d:ℝ)^(1-2*a) ≤
      (d:ℝ)*(1-2*a) * (∑ i ∈ range (n-1), if i=j then (0:ℝ) else aoThin n d a i) := by
  have dp : (0:ℝ) < d := by exact_mod_cast hd
  have cost : (d:ℝ)*((n:ℝ)/d)^(2*a) = (n:ℝ)^(2*a) * (d:ℝ)^(1-2*a) := by
    rw [Real.div_rpow (by positivity) dp.le,Real.rpow_sub dp,Real.rpow_one]
    ring
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (aoThinDelete n hd ha j)
    (mul_nonneg dp.le (sub_nonneg.mpr au.le)))
  linarith only [aoThinWhole hn hd ha au,congrArg (fun t => (1-2*a)*t) cost]

def aoThinRows (n d : ℕ) (a : ℝ) : Prop :=
  ∀ j : ℕ, (n:ℝ)*ahB n a - anFee n d a ≤ (d:ℝ)*(1-2*a) *
    (∑ i ∈ range (n-1), if i=j then (0:ℝ) else aoThin n d a i)

theorem aoThinRowsOf (hn : 4 ≤ n) (hd : 1 ≤ d) (ha : 0 < a) (au : 2*a < 1) :
    aoThinRows n d a :=
  aoThinSharp hn hd ha au

#print axioms aoThinSharp
end Pairing.Work.Growth
