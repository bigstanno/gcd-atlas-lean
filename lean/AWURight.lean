import ATUpper
import ASHalf
noncomputable section
namespace Pairing.Work.Growth
open Finset Board Filter
open scoped Topology
set_option maxHeartbeats 3000000
variable {m n p q : ℕ} {a : ℝ}

private theorem awuAltLog (hn : 4 ≤ n) : aoHighA n (1/2) ≤ 1+Real.log n := by
  refine le_trans ?_ (aoHarmonic (show 1 ≤ n by omega))
  have sub : Icc 1 (n-1) ⊆ Icc 1 n := Icc_subset_Icc le_rfl (Nat.sub_le _ _)
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (f:=fun d : ℕ => (1:ℝ)/d)
    sub (fun _ _ _ => by positivity))
  refine sum_le_sum fun d hd => ?_
  have dp : 0 < d := (mem_Icc.mp hd).1
  rw [show (2:ℝ)*(1/2)=1 by norm_num, Real.rpow_one]
  exact le_of_eq (by field_simp)

private theorem awuAltAB {A B : ℝ} (hn : 4 ≤ n) (ha : 0 < a)
    (u : aoHighA n a ≤ A) (v : ahB n a ≤ B) :
    (ahB n a)^2*aoHighA n a ≤ B^2*A := by
  have nn : 0 ≤ aoHighA n a := sum_nonneg fun _ _ => by positivity
  exact mul_le_mul (pow_le_pow_left₀ (zero_le_one.trans (ahBOne hn ha)) v 2) u nn
    (sq_nonneg _)

theorem awuAltRight (p : ℕ) (size : 500000 ≤ n) (half : ahB n (1/2) ≤ 6) :
    (ahB n (1/2))^2*aoHighA n (1/2) <
      atnFactor p*(999/1000)*(1-(1/2:ℝ))^4*(n:ℝ)^(3*(1/2:ℝ)-1) := by
  have big : (500000:ℝ) ≤ n := by exact_mod_cast size
  have np : (0:ℝ) < n := by linarith
  have rt : 707 ≤ (n:ℝ)^(1/2:ℝ) := by
    rw [← Real.sqrt_eq_rpow]
    exact Real.le_sqrt_of_sq_le (le_trans (by norm_num) big)
  have hn : 4 ≤ n := by omega
  refine (awuAltAB hn (by norm_num : (0:ℝ)<1/2) (awuAltLog hn) half).trans_lt ?_
  have t := Real.log_le_sub_one_of_pos (by positivity : 0 < (n:ℝ)^(1/2:ℝ)/2^10)
  rw [Real.log_div (by positivity) (by positivity),Real.log_rpow np,Real.log_pow] at t
  push_cast at t
  rw [show 3*(1/2:ℝ)-1=1/2 by norm_num]
  unfold atnFactor
  split <;> linarith only [rt,t,Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]


theorem awuRight (hp : p.Prime) (hq : q.Prime) (pg : 3 ≤ p) (le : p ≤ q)
    (sz : 500000 ≤ 2*(p*q)) :
    let n := 2*(p*q)
    atNull n (1/2) < atnFactor p*(n:ℝ)^(1-3*(1/2:ℝ)) := by
  intro n
  have size : 500000 ≤ n := sz
  have np : 0 < (n:ℝ) := Nat.cast_pos.mpr (by omega)
  have h : ahB n (1/2) ≤ 6 := by
    have r := aoWideRateSum hp hq pg le (by norm_num : (0:ℝ)<1/2) le_rfl
    simp only [anRate,show (2:ℝ)*(1/2)=1 by norm_num,Real.rpow_one] at r
    exact r
  have b := arNullEndpoint (atnFactorPos p) (by omega) (by norm_num) le_rfl
    (awuAltRight p size h)
  apply lt_of_mul_lt_mul_left _ (show 0 ≤ ((n:ℝ)^(1/2:ℝ))^4 by positivity)
  refine (atCost (by omega : 4 ≤ n) (by norm_num : (0:ℝ) < 1/2)).trans_lt (b.trans_eq ?_)
  rw [mul_left_comm _ (atnFactor p),← Real.rpow_mul_natCast np.le,← Real.rpow_add np,
    show (1/2:ℝ)*(↑(4:ℕ):ℝ)+(1-3*(1/2))=1+1/2 by norm_num, Real.rpow_add np,Real.rpow_one,mul_assoc]

#print axioms awuAltRight
#print axioms awuRight

end Pairing.Work.Growth
