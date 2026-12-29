import ARLocal
import ASWPrefix
noncomputable section
namespace Pairing.Work.Growth
open Finset
set_option maxHeartbeats 2100000

private theorem aswPairEven34 :
    0 ≤ 1-1/(2:ℝ)^(3/4:ℝ) ∧
    1-1/(2:ℝ)^(3/4:ℝ) ≤ 405396442499/1000000000000 := by
  have low : (594603557501:ℝ)/1000000000000 ≤ 1/(2:ℝ)^(3/4:ℝ) := by
    apply (pow_le_pow_iff_left₀ (by positivity : (0:ℝ) ≤ 594603557501/1000000000000)
      (by positivity : (0:ℝ) ≤ 1/(2:ℝ)^(3/4:ℝ)) (by decide : (4:ℕ) ≠ 0)).mp
    rw [div_pow (1:ℝ),← Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2)]
    norm_num
  have high : 1/(2:ℝ)^(3/4:ℝ) ≤ 1 :=
    (div_le_one (by positivity)).mpr (Real.one_le_rpow (by norm_num) (by norm_num))
  exact ⟨sub_nonneg.mpr high,by linarith only [low]⟩

private theorem aswPairEven32 :
    (646446609406:ℝ)/1000000000000 ≤ 1-1/(2:ℝ)^(3/2:ℝ) := by
  have h : 1/(2:ℝ)^(3/2:ℝ) ≤ 353553390594/1000000000000 := by
    apply (pow_le_pow_iff_left₀ (by positivity : (0:ℝ) ≤ 1/(2:ℝ)^(3/2:ℝ))
      (by positivity : (0:ℝ) ≤ 353553390594/1000000000000) (by decide : (2:ℕ) ≠ 0)).mp
    rw [div_pow (1:ℝ),← Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2)]
    norm_num
  linarith only [h]

theorem aswXBound : (20053026452:ℝ)/1000000 ≤ anX 1320 (3/8) := by
  rw [arLocalX,show (2:ℝ)*(3/8)=3/4 by norm_num]
  refine le_trans ?_ (sub_le_sub
    (pow_le_pow_left₀ (by positivity) aswH38L1320 2) aswH34U1320)
  norm_num

theorem aswZBound : anZ 3505934 1320 1 (3/8) ≤ (751886354:ℝ)/1000000 := by
  have h := arLocalZ (p:=1321) (q:=1327) (r:=1320)
    (by decide +kernel) (by decide +kernel) (by decide) (by decide) (3/8)
  rw [show 2*(1321*1327:ℕ)=3505934 by decide,show 1320/2=660 by decide,
      show (2:ℝ)*(3/8)=3/4 by norm_num,show (4:ℝ)*(3/8)=3/2 by norm_num] at h
  rw [h]
  have nn (r : ℕ) : 0 ≤ arH r (3/4) :=
    sum_nonneg (fun _ _ => by unfold ahPower; positivity)
  have hi := add_le_add aswH34U1320 (mul_le_mul aswPairEven34.2 aswH34U660 (nn _) (by positivity))
  have lo := add_le_add aswH32L1320 (mul_le_mul aswPairEven32 aswH32L660
    (by positivity) ((by positivity : (0:ℝ) ≤ 646446609406/1000000000000).trans aswPairEven32))
  have sq := pow_le_pow_left₀ (add_nonneg (nn _) (mul_nonneg aswPairEven34.1 (nn _))) hi 2
  exact (sub_le_sub sq lo).trans (by norm_num)

theorem aswScaleBound : anScale 3505934 2655 (3/8) ≤ (219055625:ℝ)/1000000 := by
  rw [anScale,show (2:ℝ)*(3/8)=3/4 by norm_num]
  apply (pow_le_pow_iff_left₀
    (by positivity : (0:ℝ) ≤ ((↑(3505934:ℕ):ℝ)/(↑(2655:ℕ):ℝ))^(3/4:ℝ))
    (by positivity : (0:ℝ) ≤ 219055625/1000000) (by decide : (4:ℕ) ≠ 0)).mp
  rw [← Real.rpow_mul_natCast (by positivity)]
  norm_num

#print axioms aswXBound
#print axioms aswZBound
#print axioms aswScaleBound
end Pairing.Work.Growth
