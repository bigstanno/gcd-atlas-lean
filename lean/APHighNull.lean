import APHighB
noncomputable section
namespace Pairing.Work.Growth
open Finset
set_option maxHeartbeats 1800000
variable {n p q : ℕ} {a : ℝ}

private theorem apHighSix (hn : 4 ≤ n) : aoHighA n (2/5) ≤ 6 := by
  have eq : Icc 1 (n-1) = insert 1 (Icc 2 (n-1)) := by
    ext d
    rw [mem_insert,mem_Icc,mem_Icc]
    omega
  have h := aoTail (m:=n-1) (by norm_num : (0:ℝ)<2/5) (by norm_num) (by decide : 1 ≤ 1)
  rw [aoHighA,eq,sum_insert (by simp)]
  norm_num at h ⊢
  linarith only [h]

private theorem apHighLog (hn : 4 ≤ n) : aoHighA n (1/2) ≤ 1+Real.log n := by
  refine le_trans ?_ (aoHarmonic (show 1 ≤ n by omega))
  have sub : Icc 1 (n-1) ⊆ Icc 1 n := Icc_subset_Icc le_rfl (Nat.sub_le _ _)
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (f:=fun d : ℕ => (1:ℝ)/d)
    sub (fun _ _ _ => by positivity))
  refine sum_le_sum fun d hd => ?_
  have dp : 0 < d := (mem_Icc.mp hd).1
  rw [show (2:ℝ)*(1/2)=1 by norm_num, Real.rpow_one]
  exact le_of_eq (by field_simp)

private theorem apAB {A B : ℝ} (hn : 4 ≤ n) (ha : 0 < a)
    (u : aoHighA n a ≤ A) (v : ahB n a ≤ B) :
    2*(ahB n a)^2*aoHighA n a ≤ 2*B^2*A := by
  have nn : 0 ≤ aoHighA n a := sum_nonneg fun _ _ => by positivity
  exact mul_le_mul (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (zero_le_one.trans (ahBOne hn ha)) v 2) (by norm_num)) u nn
    (by positivity)

theorem apHighLeft (hp : p.Prime) (hq : q.Prime) (pg : 3 ≤ p) (le : p ≤ q)
    (size : 10^9 ≤ 2*(p*q)) :
    let n := 2*(p*q)
    2*(ahB n (2/5))^2*aoHighA n (2/5) <
      9*(999/1000)*(1-(2/5:ℝ))^4*(n:ℝ)^(3*(2/5:ℝ)-1) := by
  intro n
  have big : (10:ℝ)^9 ≤ n := by exact_mod_cast size
  have rt : 63 ≤ (n:ℝ)^(3*(2/5:ℝ)-1) := by
    apply (pow_le_pow_iff_left₀ (by norm_num : (0:ℝ) ≤ 63)
      (by positivity : 0 ≤ (n:ℝ)^(3*(2/5:ℝ)-1)) (by decide : (5:ℕ)≠0)).mp
    rw [← Real.rpow_mul_natCast (Nat.cast_nonneg n),
      show (3*(2/5:ℝ)-1)*(↑(5:ℕ):ℝ)=1 by norm_num, Real.rpow_one]
    exact le_trans (by norm_num) big
  have hn : 4 ≤ n := by unfold n; omega
  refine (apAB hn (by norm_num : (0:ℝ)<2/5) (apHighSix hn) (apHighB hp hq pg le size)).trans_lt ?_
  linarith only [rt]

theorem apHighRight (size : 10^9 ≤ n) (card : n.divisors.card ≤ 8) :
    2*(ahB n (1/2))^2*aoHighA n (1/2) <
      9*(999/1000)*(1-(1/2:ℝ))^4*(n:ℝ)^(3*(1/2:ℝ)-1) := by
  have big : (10:ℝ)^9 ≤ n := by exact_mod_cast size
  have np : (0:ℝ) < n := by linarith
  have rt : 30000 ≤ (n:ℝ)^(1/2:ℝ) := by
    rw [← Real.sqrt_eq_rpow]
    exact Real.le_sqrt_of_sq_le (le_trans (by norm_num) big)
  have hn : 4 ≤ n := by omega
  refine (apAB hn (by norm_num : (0:ℝ)<1/2) (apHighLog hn) (aoHalfB hn card)).trans_lt ?_
  have t := Real.log_le_sub_one_of_pos (by positivity : 0 < (n:ℝ)^(1/2:ℝ)/10^5)
  rw [Real.log_div (by positivity) (by positivity),Real.log_rpow np,Real.log_pow] at t
  push_cast at t
  rw [show 3*(1/2:ℝ)-1=1/2 by norm_num]
  linarith only [rt,t,Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 10)]

theorem apNullEndpoint (size : 3000 ≤ n) (ha : 0 < a) (hi : a ≤ 1/2)
    (bound : 2*(ahB n a)^2*aoHighA n a <
      9*(999/1000)*(1-a)^4*(n:ℝ)^(3*a-1)) :
    2*aoNull n a < 9*(n:ℝ)*(n:ℝ)^a := by
  have big : (3000:ℝ) ≤ n := by exact_mod_cast size
  have np : (0:ℝ) < n := by linarith
  have hn : 4 ≤ n := by omega
  have pop : 999/1000 * (n:ℝ)^2 ≤ ahPop n := by
    unfold ahPop
    nlinarith [mul_nonneg np.le (show 0 ≤ (n:ℝ)-3000 by linarith)]
  have eq : (n:ℝ)^2 * (n:ℝ)^(3*a-1) = (n:ℝ) * ((n:ℝ)^a)^3 := by
    rw [show 3*a-1 = a*↑(3:ℕ)-1 by push_cast; ring,Real.rpow_sub np,
      Real.rpow_one,Real.rpow_mul_natCast np.le]
    field_simp
  have prod := mul_le_mul_of_nonneg_left pop (show
    0 ≤ 9*(1-a)^4*((n:ℝ)^2*(n:ℝ)^(3*a-1)) by positivity)
  have upper := aoNullUpper hn ha hi
  apply lt_of_mul_lt_mul_left _
    (show 0 ≤ ((n:ℝ)^a)^2 * (1-a)^4 * ahPop n from
      mul_nonneg (by positivity) (ahPopPos hn).le)
  calc
    _ ≤ 2*((n:ℝ)^4 * (ahB n a)^2 * aoHighA n a) := by linarith only [upper]
    _ < 9*(1-a)^4*((n:ℝ)^2*(n:ℝ)^(3*a-1))*(999/1000*(n:ℝ)^2) := by
      linarith only [mul_lt_mul_of_pos_left bound (pow_pos np 4)]
    _ ≤ _ := prod.trans_eq (by rw [eq]; ring)

/-- The full count-only null estimate, including both endpoints. -/
theorem apHighNull (hp : p.Prime) (hq : q.Prime) (pg : 3 ≤ p) (le : p ≤ q)
    (size : 10^9 ≤ 2*(p*q)) (lo : 2/5 ≤ a) (hi : a ≤ 1/2) :
    2*aoNull (2*(p*q)) a < 9*(↑(2*(p*q):ℕ):ℝ)*((↑(2*(p*q):ℕ):ℝ)^a) := by
  exact aoInterpolate (by omega)
    (apNullEndpoint (by omega) (by norm_num) (by norm_num) (apHighLeft hp hq pg le size))
    (apNullEndpoint (by omega) (by norm_num) le_rfl (apHighRight size (ahCount hp hq))) lo hi

#print axioms apHighLeft
#print axioms apHighRight
#print axioms apNullEndpoint
#print axioms apHighNull
end Pairing.Work.Growth
