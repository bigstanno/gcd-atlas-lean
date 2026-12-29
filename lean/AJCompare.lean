import AIMain
noncomputable section
namespace Pairing.Work.Growth
open Finset
set_option maxHeartbeats 2200000
variable {a : ℝ} {p q : ℕ}

/-- The cardinality of the q-multiple family compensates for its individual weights. -/
theorem ajCliqueScale {x y : ℝ} (hx : 0 < x) (hy : 6 ≤ y) (sq : y^2 ≤ 4*x)
    (lo : 2/5 ≤ a) (hi : a ≤ 1/2) :
    (1/4)*x^(1-3*a) ≤ (y-1)*(y-2) * (y^(6*a))⁻¹ := by
  have py : 0 < y := by linarith
  have us : 1-3*a ≤ 0 := by linarith
  have t : x^(1-3*a) / 2 ≤ (y^2)^(1-3*a) := by
    refine le_trans ?_ (Real.rpow_le_rpow_of_nonpos (by positivity) sq us)
    rw [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 4) hx.le]
    have b : (1/2:ℝ) ≤ (4:ℝ)^(1-3*a) := by
      refine le_trans ?_ (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 4)
        (show -(1/2:ℝ) ≤ 1-3*a by linarith))
      rw [Real.rpow_neg (by norm_num : (0:ℝ) ≤ 4),← Real.sqrt_eq_rpow]
      rw [show (4:ℝ) = 2^2 by norm_num, Real.sqrt_sq (by norm_num : (0:ℝ) ≤ 2)]
      norm_num
    linarith only [mul_le_mul_of_nonneg_right b (Real.rpow_pos_of_pos hx (1-3*a)).le]
  rw [← Real.rpow_natCast_mul py.le,Nat.cast_ofNat,show (2:ℝ)*(1-3*a) = 2-6*a by ring,
    Real.rpow_sub py,Real.rpow_two,div_eq_mul_inv (y^2)] at t
  have u : y^2/2 ≤ (y-1)*(y-2) := by nlinarith
  linarith only [t,mul_le_mul_of_nonneg_right u (inv_nonneg.mpr (Real.rpow_pos_of_pos py (6*a)).le)]

theorem ajCompare (pg : 3 ≤ p) (le : p ≤ q) (lo : 2/5 ≤ a) (hi : a ≤ 1/2) :
    let m := 2*(p*q)-1
    (1/4)*(m:ℝ)^(1-3*a) ≤
      ((2*(p:ℝ)-1)*(2*(p:ℝ)-2))*(((2*(p:ℝ))^(6*a))⁻¹) := by
  intro m
  have h : p^2 ≤ m := by
    rw [sq]
    have := Nat.mul_le_mul_left p le
    have := Nat.mul_le_mul pg (pg.trans le)
    unfold m
    omega
  have hp : (3:ℝ) ≤ p := by exact_mod_cast pg
  have ub : (p:ℝ)^2 ≤ m := by exact_mod_cast h
  exact ajCliqueScale (by nlinarith) (by linarith) (by nlinarith) lo hi
#print axioms ajCompare
end Pairing.Work.Growth
