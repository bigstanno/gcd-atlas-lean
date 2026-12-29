import ZConvex
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
noncomputable section
namespace Pairing.Work.Growth
open Board Finset Equiv Filter
open scoped Topology
set_option maxHeartbeats 540000
set_option maxRecDepth 18000


theorem zLog4096 : Real.log 4096 ≤ 9 := by
  rw [show (4096:ℝ) = 2^(12:ℕ) by norm_num,Real.log_pow]
  norm_num
  linarith only [Real.log_two_lt_d9]

theorem zHalfRange {m p q : ℕ} (pp : 3 ≤ p) (le : p ≤ q) (large : 4096 ≤ q)
    (em : m+1 = 2*(p*q)) :
    4 * (1 + Real.log m) * 16^2 * (2*(p:ℝ)) < 6 * ((m:ℝ)-1) := by
  have hg : (4096:ℝ) ≤ q := by exact_mod_cast large
  have pg : (3:ℝ) ≤ p := by exact_mod_cast pp
  have l : (p:ℝ) ≤ q := by exact_mod_cast le
  have eq : (m:ℝ)+1 = 2*((p:ℝ)*q) := by exact_mod_cast em
  have mq : 0 < m := by have := Nat.le_mul_of_pos_right p (by omega : 0 < q); omega
  have q0 : 0 < (q:ℝ) := by positivity
  have ml : Real.log m ≤ Real.log (2*((q:ℝ)*q)) :=
    Real.log_le_log (by positivity) (by linarith only [eq,mul_le_mul_of_nonneg_right l q0.le])
  rw [Real.log_mul (by norm_num) (by positivity),Real.log_mul q0.ne' q0.ne'] at ml
  have u := Real.log_le_sub_one_of_pos (show 0 < (q:ℝ)/4096 by positivity)
  rw [Real.log_div q0.ne' (by norm_num)] at u
  have top : 1 + Real.log m ≤ (q:ℝ) / 190 := by
    linarith only [u,ml,zLog4096,Real.log_two_lt_d9,hg]
  linarith only [eq,mul_le_mul_of_nonneg_right top (show 0 ≤ (p:ℝ) by positivity),
    mul_le_mul pg hg (by norm_num) (by positivity)]

#print axioms zLog4096
#print axioms zHalfRange
end Pairing.Work.Growth
