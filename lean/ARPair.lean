import ARLocal
import ARPrefix
noncomputable section
namespace Pairing.Work.Growth
open Finset
set_option maxHeartbeats 2100000

private theorem arPairEven34 :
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

private theorem arPairEven32 :
    (646446609406:ℝ)/1000000000000 ≤ 1-1/(2:ℝ)^(3/2:ℝ) := by
  have h : 1/(2:ℝ)^(3/2:ℝ) ≤ 353553390594/1000000000000 := by
    apply (pow_le_pow_iff_left₀ (by positivity : (0:ℝ) ≤ 1/(2:ℝ)^(3/2:ℝ))
      (by positivity : (0:ℝ) ≤ 353553390594/1000000000000) (by decide : (2:ℕ) ≠ 0)).mp
    rw [div_pow (1:ℝ),← Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2)]
    norm_num
  linarith only [h]

theorem arXBound : (20014751971:ℝ)/1000000 ≤ anX 1318 (3/8) := by
  rw [arLocalX,show (2:ℝ)*(3/8)=3/4 by norm_num]
  refine le_trans ?_ (sub_le_sub
    (pow_le_pow_left₀ (by positivity) arH38L1318 2) arH34U1318)
  norm_num

theorem arZBound : anZ 3484798 1318 1 (3/8) ≤ (751212985:ℝ)/1000000 := by
  have h := arLocalZ (p:=1319) (q:=1321) (r:=1318)
    (by decide +kernel) (by decide +kernel) (by decide) (by decide) (3/8)
  rw [show 2*(1319*1321:ℕ)=3484798 by decide,show 1318/2=659 by decide,
      show (2:ℝ)*(3/8)=3/4 by norm_num,show (4:ℝ)*(3/8)=3/2 by norm_num] at h
  rw [h]
  have nn (r : ℕ) : 0 ≤ arH r (3/4) :=
    sum_nonneg (fun _ _ => by unfold ahPower; positivity)
  have hi := add_le_add arH34U1318 (mul_le_mul arPairEven34.2 arH34U659 (nn _) (by positivity))
  have lo := add_le_add arH32L1318 (mul_le_mul arPairEven32 arH32L659
    (by positivity) ((by positivity : (0:ℝ) ≤ 646446609406/1000000000000).trans arPairEven32))
  have sq := pow_le_pow_left₀ (add_nonneg (nn _) (mul_nonneg arPairEven34.1 (nn _))) hi 2
  exact (sub_le_sub sq lo).trans (by norm_num)

theorem arScaleBound : anScale 3484798 2643 (3/8) ≤ (218806558:ℝ)/1000000 := by
  rw [anScale,show (2:ℝ)*(3/8)=3/4 by norm_num]
  apply (pow_le_pow_iff_left₀
    (by positivity : (0:ℝ) ≤ ((↑(3484798:ℕ):ℝ)/(↑(2643:ℕ):ℝ))^(3/4:ℝ))
    (by positivity : (0:ℝ) ≤ 218806558/1000000) (by decide : (4:ℕ) ≠ 0)).mp
  rw [← Real.rpow_mul_natCast (by positivity)]
  norm_num

#print axioms arXBound
#print axioms arZBound
#print axioms arScaleBound
end Pairing.Work.Growth
