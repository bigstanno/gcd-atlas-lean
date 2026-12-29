import ATUpper
noncomputable section
namespace Pairing.Work.Growth
open Finset
set_option maxHeartbeats 2500000
variable {n p q : ℕ} {a : ℝ}

private theorem atpRpow (hi : a ≤ 1/2) {d : ℕ} (hd : 0 < d) :
    (d:ℝ)^(2*a) ≤ d := by
  have h : (1:ℝ) ≤ d := by exact_mod_cast hd
  exact (Real.rpow_le_rpow_of_exponent_le h (show 2*a ≤ 1 by linarith)).trans_eq
    (Real.rpow_one _)

private theorem atpB (hp : p.Prime) (hq : q.Prime) (pg : 3 ≤ p) (le : p ≤ q)
    (ha : 0 < a) (hi : a ≤ 1/2) : ahB (2*(p*q)) a ≤ 6 := by
  refine le_trans ?_ (aoWideRateSum hp hq pg le ha hi)
  unfold ahB anRate
  refine sum_le_sum fun d hd => ?_
  have dp := Nat.pos_of_mem_divisors hd
  exact div_le_div_of_nonneg_left (afJPos ha dp).le (by positivity) (atpRpow hi dp)

private theorem atpLog (hn : 4 ≤ n) (hi : a ≤ 1/2) :
    aoHighA n a ≤ 1+Real.log n := by
  refine le_trans ?_ (aoHarmonic (show 1 ≤ n by omega))
  have sub : Icc 1 (n-1) ⊆ Icc 1 n := Icc_subset_Icc le_rfl (Nat.sub_le _ _)
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (f:=fun d : ℕ => (1:ℝ)/d)
    sub (fun _ _ _ => by positivity))
  refine sum_le_sum fun d hd => ?_
  have dp : 0 < d := (mem_Icc.mp hd).1
  refine (div_le_div_of_nonneg_right (atpRpow hi dp) (sq_nonneg _)).trans_eq ?_
  field_simp

/-- A single tangent for the logarithm in the variable x^(97/100).
The lower bound on that power is an integer comparison. -/
private theorem atpMargin {x : ℝ} (hx : 9492 ≤ x) (lo : 99/200 ≤ a) (hi : a ≤ 1/2) :
    6^2*(1+Real.log x) < (41/50*x^(3*a-1))*(999/1000)*(1-a)^4*x^(3*a-1) := by
  have xp : 0 < x := by linarith
  have rt : 7200 ≤ x^(97/100:ℝ) := by
    refine amRoot (by linarith) (by norm_num) 97 100 (by decide) ?_ (by norm_num)
    exact le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) hx 97)
  have t := Real.log_le_sub_one_of_pos (by positivity : 0 < x^(97/100:ℝ)/2^13)
  rw [Real.log_div (by positivity) (by positivity),Real.log_rpow xp,Real.log_pow] at t
  push_cast at t
  have slack : 6^2*(1+Real.log x) < 41/50*(999/1000)*((1/2:ℝ)^4*x^(97/100:ℝ)) := by
    linarith only [rt,t,Real.log_two_lt_d9]
  have u : x^(97/100:ℝ) ≤ x^(3*a-1)*x^(3*a-1) := by
    rw [← Real.rpow_add xp]
    exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
  have k := mul_le_mul (pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1/2)
    (show 1/2 ≤ 1-a by linarith) 4) u (by positivity) (by positivity)
  linarith only [slack,k]

/-- Uniform comparison for the independent baseline close to one half. -/
theorem atpNull (hp : p.Prime) (hq : q.Prime) (pg : 3 ≤ p) (le : p ≤ q)
    (size : 9492 ≤ 2*(p*q)) (lo : 99/200 ≤ a) (hi : a ≤ 1/2) :
    atNull (2*(p*q)) a < 41/50 := by
  let n := 2*(p*q)
  have hn : 4 ≤ n := by unfold n; omega
  have big : (9492:ℝ) ≤ n := by exact_mod_cast size
  have np : (0:ℝ) < n := by linarith
  have ha : 0 < a := by linarith
  have bn : 0 ≤ ahB n a := zero_le_one.trans (ahBOne hn ha)
  have an : 0 ≤ aoHighA n a := sum_nonneg fun _ _ => by positivity
  have cap : (ahB n a)^2*aoHighA n a ≤ 6^2*(1+Real.log n) :=
    mul_le_mul (pow_le_pow_left₀ bn (atpB hp hq pg le ha hi) 2)
      (atpLog hn hi) an (by positivity)
  have top := arNullEndpoint (by positivity : 0 ≤ 41/50*(n:ℝ)^(3*a-1))
    (by unfold n; omega : 3000 ≤ n) ha hi (cap.trans_lt (atpMargin big lo hi))
  apply lt_of_mul_lt_mul_left _ (show 0 ≤ ((n:ℝ)^a)^4 by positivity)
  refine (atCost hn ha).trans_lt (top.trans_eq ?_)
  rw [show 3*a-1 = a*↑(3:ℕ)-1 by push_cast; ring,Real.rpow_sub np,
      Real.rpow_one,Real.rpow_mul_natCast np.le]
  field_simp

#print axioms atpNull
end Pairing.Work.Growth
