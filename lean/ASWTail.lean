import ASWPrefix
import ASWJordan
noncomputable section
namespace Pairing.Work.Growth
open Finset
set_option maxHeartbeats 2100000
variable {n d e r g : ℕ} {a : ℝ}

attribute [local irreducible] arH afJ
private theorem aswStartU : (2654:ℝ)^(5/8:ℝ) ≤ (1380187450058:ℝ)/10000000000 := by
  apply (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by decide : (8:ℕ) ≠ 0)).mp
  rw [← Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2654)]
  norm_num

private theorem aswStartL : (71768573232:ℝ)/10000000000 ≤ (2653:ℝ)^(1/4:ℝ) := by
  apply (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by decide : (4:ℕ) ≠ 0)).mp
  rw [← Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2653)]
  norm_num

private theorem aswEndL1 : (123169260821181:ℝ)/10000000000 ≤ (3505934:ℝ)^(5/8:ℝ) := by
  apply (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by decide : (8:ℕ) ≠ 0)).mp
  rw [← Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 3505934)]
  norm_num

private theorem aswEndU1 : (3505933:ℝ)^(1/4:ℝ) ≤ (432713956665:ℝ)/10000000000 := by
  apply (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by decide : (4:ℕ) ≠ 0)).mp
  rw [← Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 3505933)]
  norm_num


theorem aswH38L3505933 : (19705985640824964:ℝ)/1000000000000 ≤ arH 3505933 (3/8) := by
  have h := arHLower (K:=2653) (m:=3505933) (by decide) (by decide)
    (by norm_num : (0:ℝ)<3/8) (by norm_num)
  norm_num at h
  linarith only [h,aswStartU,aswEndL1,aswH38L2653]

theorem aswH34U3505933 : arH 3505933 (3/4) ≤ (169645649809761:ℝ)/1000000000000 := by
  have h := arHUpper (K:=2653) (m:=3505933) (by decide) (by decide)
    (by norm_num : (0:ℝ)<3/4) (by norm_num)
  norm_num at h
  linarith only [h,aswStartL,aswEndU1,aswH34U2653]

private theorem aswEndL2 : (79865384675017:ℝ)/10000000000 ≤ (1752967:ℝ)^(5/8:ℝ) := by
  apply (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by decide : (8:ℕ) ≠ 0)).mp
  rw [← Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 1752967)]
  norm_num

private theorem aswEndU2 : (1752966:ℝ)^(1/4:ℝ) ≤ (363867589043:ℝ)/10000000000 := by
  apply (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by decide : (4:ℕ) ≠ 0)).mp
  rw [← Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 1752966)]
  norm_num


theorem aswH38L1752966 : (12777365457438724:ℝ)/1000000000000 ≤ arH 1752966 (3/8) := by
  have h := arHLower (K:=2653) (m:=1752966) (by decide) (by decide)
    (by norm_num : (0:ℝ)<3/8) (by norm_num)
  norm_num at h
  linarith only [h,aswStartU,aswEndL2,aswH38L2653]

theorem aswH34U1752966 : arH 1752966 (3/4) ≤ (142107102760961:ℝ)/1000000000000 := by
  have h := arHUpper (K:=2653) (m:=1752966) (by decide) (by decide)
    (by norm_num : (0:ℝ)<3/4) (by norm_num)
  norm_num at h
  linarith only [h,aswStartL,aswEndU2,aswH34U2653]

theorem aswH38L1 : (1000000000000:ℝ)/1000000000000 ≤ arH 1 (3/8) := by
  norm_num [arH,ahPower]
theorem aswH34U1 : arH 1 (3/4) ≤ (1000000000000:ℝ)/1000000000000 := by
  norm_num [arH,ahPower]

#print axioms aswH38L3505933
#print axioms aswH34U3505933
end Pairing.Work.Growth
