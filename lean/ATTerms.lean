import ATFive
import ATRDef
noncomputable section
namespace Pairing.Work.Growth
open Finset Board
set_option maxHeartbeats 3000000
variable {n p q i j : ℕ} {a : ℝ}

private theorem attPower {y g x z : ℝ} (yp : 0 < y) (hg : 1 ≤ g)
    (xp : 0 < x) (zp : 0 < z) (xl : 1 ≤ y*x) (zl : 1 ≤ y*z) (lo : 3/8 ≤ a) :
    (y^2)^(1-3*a) * ((g^(3/4:ℝ) * (x^(3/4:ℝ)*z^(3/4:ℝ))) / (y^(1/4:ℝ))^2) ≤
      ((g*x*z/y)^2)^a := by
  have gp : 0 < g := by linarith
  have big : 1 ≤ g*(y*x)*(y*z) := one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le hg xl) zl
  have h := Real.rpow_le_rpow_of_exponent_le big
    (show (3/4:ℝ) ≤ 2*a by linarith)
  have v := mul_le_mul_of_nonneg_right h
    (show 0 ≤ y^(-(6*a)) by positivity)
  have id : (g*x*z/y) = g*(y*x)*(y*z)/y^3 := by field_simp
  conv_rhs => rw [id,← Real.rpow_natCast_mul (by positivity),Nat.cast_ofNat,Real.div_rpow (by positivity)
    (by positivity),← Real.rpow_natCast_mul yp.le,div_eq_mul_inv,← Real.rpow_neg yp.le,
    show -(↑(3:ℕ)*(2*a))= -(6*a) by push_cast;ring]
  refine le_trans (le_of_eq ?_) v
  conv_rhs =>
    rw [Real.mul_rpow (by positivity) (by positivity),Real.mul_rpow gp.le (by positivity),
      Real.mul_rpow yp.le xp.le,Real.mul_rpow yp.le zp.le]
  have e : (y^2)^(1-3*a) = (y^(1/4:ℝ))^2 * (y^(3/4:ℝ))^2 * y^(-(6*a)) := by
    rw [← Real.rpow_natCast_mul yp.le,← Real.rpow_mul_natCast yp.le,
      ← Real.rpow_mul_natCast yp.le,← Real.rpow_add yp,← Real.rpow_add yp]
    congr 1
    push_cast
    ring
  rw [e]
  field_simp

private theorem attOne (i j : ℕ) (hn : 0 < n) (hi : i < n-1) (hj : j < n-1) (lo : 3/8 ≤ a) :
    ((n:ℝ)^2)^(1-3*a) * (((Nat.gcd (i+1) (j+1):ℝ)^(3/4:ℝ) *
        (atrF n i * atrF n j)) / ((n:ℝ)^(1/4:ℝ))^2) ≤
      Arrival.kernel a i j * (Arrival.kernel a i (n-1)*Arrival.kernel a j (n-1)) := by
  have gp (i j : ℕ) : (1:ℝ) ≤ (Nat.gcd (i+1) j : ℝ) := by
    exact_mod_cast Nat.gcd_pos_of_pos_left j (Nat.succ_pos i)
  have lower (k : ℕ) (hk : k < n-1) :
      1 ≤ (n:ℝ)*((Nat.gcd (k+1) n:ℝ)/((k:ℝ)+1)) := by
    rw [← mul_div_assoc,one_le_div (by positivity)]
    exact le_trans (by exact_mod_cast (show k+1 ≤ n by omega))
      (le_mul_of_one_le_right (by positivity) (gp k n))
  have g := gp i n
  have h := gp j n
  have t := attPower (y:=(n:ℝ)) (x:=(Nat.gcd (i+1) n:ℝ)/((i:ℝ)+1))
    (z:=(Nat.gcd (j+1) n:ℝ)/((j:ℝ)+1)) (by positivity) (gp i (j+1))
    (by positivity) (by positivity) (lower i hi) (lower j hj) lo
  refine t.trans_eq ?_
  simp only [Halves.power a,Study03.kernelValue,← Arrival.castSize,Nat.sub_add_cancel hn,
    Nat.cast_add_one]
  rw [← Real.mul_rpow (by positivity) (by positivity),← Real.mul_rpow (by positivity) (by positivity)]
  congr 1
  field_simp

private theorem attEven (n i j : ℕ) :
    atrF n i * atrF n j + 68/100*(atrE n i * atrE n j) ≤
    (Nat.gcd (i+1) (j+1):ℝ)^(3/4:ℝ) * (atrF n i * atrF n j) := by
  have gp := Nat.gcd_pos_of_pos_left (j+1) (Nat.succ_pos i)
  have nn : 0 ≤ atrF n i * atrF n j := by unfold atrF; positivity
  have w := Real.one_le_rpow (show (1:ℝ) ≤ Nat.gcd (i+1) (j+1) by exact_mod_cast gp)
    (by norm_num : (0:ℝ) ≤ 3/4)
  have h := le_mul_of_one_le_left nn w
  unfold atrE
  split_ifs with u v
  · have d : 2 ≤ Nat.gcd (i+1) (j+1) := Nat.le_of_dvd gp (Nat.dvd_gcd u v)
    have z : (168:ℝ)/100 ≤ (2:ℝ)^(3/4:ℝ) := by
      apply (pow_le_pow_iff_left₀ (by norm_num : (0:ℝ) ≤ 168/100)
        (by positivity : (0:ℝ) ≤ (2:ℝ)^(3/4:ℝ)) (by decide : (4:ℕ) ≠ 0)).mp
      rw [← Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2)]
      norm_num
    have hi := z.trans (Real.rpow_le_rpow (by norm_num) (show (2:ℝ) ≤ Nat.gcd (i+1) (j+1) by exact_mod_cast d) (by norm_num))
    linarith only [mul_le_mul_of_nonneg_right hi nn]
  all_goals simpa using h

theorem attObs (hn : 0 < n) (lo : 3/8 ≤ a) :
    ((n:ℝ)^2)^(1-3*a) * ((ahQ n (atrF n)+68/100*ahQ n (atrE n)) /
      ((n:ℝ)^(1/4:ℝ))^2) ≤ atObs n a := by
  rw [ahQFin,ahQFin,mul_sum,← sum_add_distrib,sum_div,mul_sum]
  refine sum_le_sum fun k _ => ?_
  exact (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
    (attEven n k.1 k.2) (sq_nonneg _)) (by positivity)).trans
      (attOne k.1 k.2 hn k.1.isLt k.2.isLt lo)

#print axioms attObs
end Pairing.Work.Growth
