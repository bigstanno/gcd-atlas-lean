import ARPrefix
import ARJordan
noncomputable section
namespace Pairing.Work.Growth
open Finset
set_option maxHeartbeats 2100000
variable {n d e r g : ℕ} {a : ℝ}

attribute [local irreducible] arH afJ
private theorem arStartU : (2642:ℝ)^(5/8:ℝ) ≤ (1376283832954:ℝ)/10000000000 := by
  apply (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by decide : (8:ℕ) ≠ 0)).mp
  rw [← Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2642)]
  norm_num

private theorem arStartL : (71687279645:ℝ)/10000000000 ≤ (2641:ℝ)^(1/4:ℝ) := by
  apply (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by decide : (4:ℕ) ≠ 0)).mp
  rw [← Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2641)]
  norm_num

private theorem arEndL1 : (122704645622800:ℝ)/10000000000 ≤ (3484798:ℝ)^(5/8:ℝ) := by
  apply (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by decide : (8:ℕ) ≠ 0)).mp
  rw [← Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 3484798)]
  norm_num

private theorem arEndU1 : (3484797:ℝ)^(1/4:ℝ) ≤ (432060308152:ℝ)/10000000000 := by
  apply (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by decide : (4:ℕ) ≠ 0)).mp
  rw [← Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 3484797)]
  norm_num


theorem arH38L3484797 : (19631647164854821:ℝ)/1000000000000 ≤ arH 3484797 (3/8) := by
  have h := arHLower (K:=2641) (m:=3484797) (by decide) (by decide)
    (by norm_num : (0:ℝ)<3/8) (by norm_num)
  norm_num at h
  linarith only [h,arStartU,arEndL1,arH38L2641]

theorem arH34U3484797 : arH 3484797 (3/4) ≤ (169384195010795:ℝ)/1000000000000 := by
  have h := arHUpper (K:=2641) (m:=3484797) (by decide) (by decide)
    (by norm_num : (0:ℝ)<3/4) (by norm_num)
  norm_num at h
  linarith only [h,arStartL,arEndU1,arH34U2641]

private theorem arEndL2 : (79564118991541:ℝ)/10000000000 ≤ (1742399:ℝ)^(5/8:ℝ) := by
  apply (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by decide : (8:ℕ) ≠ 0)).mp
  rw [← Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 1742399)]
  norm_num

private theorem arEndU2 : (1742398:ℝ)^(1/4:ℝ) ≤ (363317938234:ℝ)/10000000000 := by
  apply (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by decide : (4:ℕ) ≠ 0)).mp
  rw [← Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 1742398)]
  norm_num


theorem arH38L1742398 : (12729162903853381:ℝ)/1000000000000 ≤ arH 1742398 (3/8) := by
  have h := arHLower (K:=2641) (m:=1742398) (by decide) (by decide)
    (by norm_num : (0:ℝ)<3/8) (by norm_num)
  norm_num at h
  linarith only [h,arStartU,arEndL2,arH38L2641]

theorem arH34U1742398 : arH 1742398 (3/4) ≤ (141887247043595:ℝ)/1000000000000 := by
  have h := arHUpper (K:=2641) (m:=1742398) (by decide) (by decide)
    (by norm_num : (0:ℝ)<3/4) (by norm_num)
  norm_num at h
  linarith only [h,arStartL,arEndU2,arH34U2641]

theorem arH38L1 : (1000000000000:ℝ)/1000000000000 ≤ arH 1 (3/8) := by
  norm_num [arH,ahPower]
theorem arH34U1 : arH 1 (3/4) ≤ (1000000000000:ℝ)/1000000000000 := by
  norm_num [arH,ahPower]

#print axioms arH38L3484797
#print axioms arH34U3484797
end Pairing.Work.Growth
