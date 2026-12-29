import AOHighB
import AOTail
noncomputable section
namespace Pairing.Work.Growth
open Finset
set_option maxHeartbeats 1800000
variable {n p q : ℕ} {a : ℝ}

def aoHighA (n : ℕ) (a : ℝ) :=
  ∑ d ∈ Icc 1 (n-1), (d:ℝ)^(2*a) / (d:ℝ)^2

private theorem aoHighSix (hn : 4 ≤ n) : aoHighA n (2/5) ≤ 6 := by
  have eq : Icc 1 (n-1) = insert 1 (Icc 2 (n-1)) := by
    ext d
    rw [mem_insert,mem_Icc,mem_Icc]
    omega
  have h := aoTail (m:=n-1) (by norm_num : (0:ℝ)<2/5) (by norm_num) (by decide : 1 ≤ 1)
  rw [aoHighA,eq,sum_insert (by simp)]
  norm_num at h ⊢
  linarith only [h]

private theorem aoHighLog (hn : 4 ≤ n) : aoHighA n (1/2) ≤ 1+Real.log n := by
  refine le_trans ?_ (aoHarmonic (show 1 ≤ n by omega))
  have sub : Icc 1 (n-1) ⊆ Icc 1 n := Icc_subset_Icc le_rfl (Nat.sub_le _ _)
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (f:=fun d : ℕ => (1:ℝ)/d)
    sub (fun _ _ _ => by positivity))
  refine sum_le_sum fun d hd => ?_
  have dp : 0 < d := (mem_Icc.mp hd).1
  rw [show (2:ℝ)*(1/2)=1 by norm_num, Real.rpow_one]
  exact le_of_eq (by field_simp)

private theorem aoAB {A B : ℝ} (hn : 4 ≤ n) (ha : 0 < a)
    (u : aoHighA n a ≤ A) (v : ahB n a ≤ B) :
    2*(ahB n a)^2*aoHighA n a ≤ 2*B^2*A := by
  have nn : 0 ≤ aoHighA n a := sum_nonneg fun _ _ => by positivity
  exact mul_le_mul (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (zero_le_one.trans (ahBOne hn ha)) v 2) (by norm_num)) u nn
    (by positivity)

theorem aoHighLeft (hp : p.Prime) (hq : q.Prime) (pg : 3 ≤ p) (le : p ≤ q)
    (size : 10^10 ≤ 2*(p*q)) :
    let n := 2*(p*q)
    2*(ahB n (2/5))^2*aoHighA n (2/5) <
      9*(999/1000)*(1-(2/5:ℝ))^4*(n:ℝ)^(3*(2/5:ℝ)-1) := by
  intro n
  have big : (10:ℝ)^10 ≤ n := by exact_mod_cast size
  have rt : 100 ≤ (n:ℝ)^(3*(2/5:ℝ)-1) := by
    apply (pow_le_pow_iff_left₀ (by norm_num : (0:ℝ) ≤ 100)
      (by positivity : 0 ≤ (n:ℝ)^(3*(2/5:ℝ)-1)) (by decide : (5:ℕ)≠0)).mp
    rw [← Real.rpow_mul_natCast (Nat.cast_nonneg n),
      show (3*(2/5:ℝ)-1)*(↑(5:ℕ):ℝ)=1 by norm_num, Real.rpow_one]
    exact le_trans (by norm_num) big
  have hn : 4 ≤ n := by unfold n; omega
  refine (aoAB hn (by norm_num : (0:ℝ)<2/5) (aoHighSix hn) (aoHighB hp hq pg le size)).trans_lt ?_
  linarith only [rt]

theorem aoHighRight (size : 10^10 ≤ n) (card : n.divisors.card ≤ 8) :
    2*(ahB n (1/2))^2*aoHighA n (1/2) <
      9*(999/1000)*(1-(1/2:ℝ))^4*(n:ℝ)^(3*(1/2:ℝ)-1) := by
  have big : (10:ℝ)^10 ≤ n := by exact_mod_cast size
  have np : (0:ℝ) < n := by linarith
  have rt : 10^5 ≤ (n:ℝ)^(1/2:ℝ) := by
    rw [← Real.sqrt_eq_rpow]
    exact Real.le_sqrt_of_sq_le (le_trans (by norm_num) big)
  have hn : 4 ≤ n := by omega
  refine (aoAB hn (by norm_num : (0:ℝ)<1/2) (aoHighLog hn) (aoHalfB hn card)).trans_lt ?_
  have t := Real.log_le_sub_one_of_pos (by positivity : 0 < (n:ℝ)^(1/2:ℝ)/10^5)
  rw [Real.log_div (by positivity) (by positivity),Real.log_rpow np,Real.log_pow] at t
  push_cast at t
  rw [show 3*(1/2:ℝ)-1=1/2 by norm_num]
  linarith only [rt,t,Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 10)]

#print axioms aoHighLeft
#print axioms aoHighRight
end Pairing.Work.Growth
