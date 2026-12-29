import ATUpper
import ATPWeak
noncomputable section
namespace Pairing.Work.Growth
open Finset Board
set_option maxHeartbeats 3000000
variable {n p q i j : ℕ} {a : ℝ}

/-- A lower bound on the observed sum of the twenty ordered triangles. -/
theorem atFiveBound (lo : 3/8 ≤ a) (hi : a ≤ 1/2) :
    41/50 ≤ atObs 6 a := by
  let u := (6:ℝ)^(1/4:ℝ)
  let b := ahQ 6 (atrF 6) + 68/100*ahQ 6 (atrE 6)
  have w : 109/5*u^3 ≤ 687/100*b := by
    simpa only [show 2*(3:ℕ) = 6 by decide, Nat.cast_ofNat] using
      (atsEndpoints (p:=3) (by decide) (by decide) (by decide))
  have ul : 39/25 ≤ u := by
    unfold u
    apply (pow_le_pow_iff_left₀ (by norm_num : (0:ℝ) ≤ 39/25)
      (by positivity : (0:ℝ) ≤ (6:ℝ)^(1/4:ℝ)) (by decide : (4:ℕ) ≠ 0)).mp
    rw [← Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 6)]
    norm_num
  have r : 123/25 ≤ b/u^2 := by
    rw [le_div_iff₀ (by unfold u; positivity)]
    linarith only [w,sq_nonneg u,mul_le_mul_of_nonneg_right ul (sq_nonneg u)]
  have h : 1/6 ≤ ((6:ℝ)^2)^(1-3*a) := by
    refine le_trans (b:=((6:ℝ)^2)^(-(1/2):ℝ)) ?_
      (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith))
    rw [Real.rpow_neg (by norm_num : (0:ℝ) ≤ 6^2), ← Real.sqrt_eq_rpow,
      Real.sqrt_sq (by norm_num : (0:ℝ) ≤ 6)]
    norm_num
  refine le_trans ?_ (attObs (by decide : 0 < 6) lo)
  have t := mul_le_mul h r (by norm_num) (by positivity)
  simpa only [Nat.cast_ofNat,show (1/6:ℝ)*(123/25)=41/50 by norm_num] using t

theorem atFiveShort (q : ℕ) (big : 1582 ≤ q) (ap : 0 < a) (hi : a ≤ 1/4) :
    atObs 6 a < atNull (6*q) a :=
  atpWeak (by omega) ap hi

#print axioms atFiveBound
#print axioms atFiveShort
end Pairing.Work.Growth
