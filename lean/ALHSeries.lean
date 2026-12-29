import AKMain
noncomputable section
namespace Pairing.Work.Growth
open Finset
set_option maxHeartbeats 2400000
variable {p q n : ℕ} {a : ℝ} {K : Finset ℕ}
private def alhSum (s : ℝ) (r : ℕ) : ℝ :=
  ∑ i ∈ range r, 1 / (((i:ℝ)+1)^s)

/-- Concavity of the complementary power, including the zero left endpoint. -/
private theorem alhTangent {s x y : ℝ} (hs : 0 < s) (su : s < 1) (hx : 0 < x)
    (hy : 0 ≤ y) :
    y^(1-s) ≤ x^(1-s) + (1-s)*(y-x)/x^s := by
  have h : -1 ≤ y/x-1 := by linarith only [div_nonneg hy hx.le]
  have w := rpow_one_add_le_one_add_mul_self h (sub_nonneg.mpr su.le) (sub_le_self 1 hs.le)
  rw [show 1+(y/x-1) = y/x by ring, Real.div_rpow hy hx.le, div_le_iff₀ (by positivity)] at w
  refine w.trans_eq ?_
  rw [Real.rpow_sub hx, Real.rpow_one]
  field_simp

private theorem alhSumLo {s : ℝ} (hs : 0 < s) (su : s < 1) (r : ℕ) :
    ((r:ℝ)+1)^(1-s)-1 ≤ (1-s)*alhSum s r := by
  induction r with
  | zero => simp [alhSum]
  | succ r ih =>
    have h := alhTangent hs su (show 0 < (r:ℝ)+1 by positivity)
      (show 0 ≤ (r:ℝ)+1+1 by positivity)
    rw [show (r:ℝ)+1+1-(r+1) = 1 by ring, div_eq_mul_inv] at h
    unfold alhSum at ih ⊢
    rw [sum_range_succ, Nat.cast_succ, one_div]
    linarith only [h,ih]

private theorem alhQRow (n : ℕ) (f : ℕ → ℝ) :
    ahQ n f = ∑ i ∈ range (n-1), f i *
      (∑ j ∈ range (n-1), if j=i then (0:ℝ) else f j) := by
  unfold ahQ Study03.pairs
  refine sum_congr rfl fun i _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun j _ => ?_
  simp [eq_comm]

def alhVec (i : ℕ) := 1 / (((i:ℝ)+1)^(3/4:ℝ))

theorem alhQ (hn : 6 ≤ n) :
    let u := (n:ℝ)^(1/4:ℝ)
    let w := 4*(u-1)
    w*(w-1) ≤ ahQ n alhVec := by
  intro u w
  have p : (0:ℝ) < n := by positivity
  have t : (3:ℝ)/2 ≤ u := by
    apply (pow_le_pow_iff_left₀ (by norm_num : (0:ℝ) ≤ 3/2)
      (by unfold u; positivity : 0 ≤ u) (by decide : (4:ℕ) ≠ 0)).mp
    unfold u
    rw [← Real.rpow_mul_natCast p.le, show (1/4:ℝ)*(↑(4:ℕ):ℝ)=1 by norm_num,Real.rpow_one]
    linarith [show (6:ℝ) ≤ n by exact_mod_cast hn]
  have sum : w ≤ ∑ i ∈ range (n-1), alhVec i := by
    have b := alhSumLo (by norm_num : (0:ℝ)<3/4) (by norm_num) (n-1)
    rw [← Nat.cast_add_one,Nat.sub_add_cancel (by omega), show 1-3/4=(1/4:ℝ) by norm_num] at b
    change w ≤ alhSum (3/4) (n-1)
    unfold w u
    linarith
  have lo (i : ℕ) : 0 ≤ alhVec i := by unfold alhVec; positivity
  have hi (i : ℕ) : alhVec i ≤ 1 := by
    unfold alhVec
    exact div_le_one_of_le₀ (Real.one_le_rpow (by simp) (by norm_num)) (by positivity)
  rw [alhQRow]
  refine (mul_le_mul_of_nonneg_right sum (by unfold w; linarith : 0 ≤ w-1)).trans ?_
  rw [sum_mul]
  refine sum_le_sum fun i hi' => mul_le_mul_of_nonneg_left ?_ (lo i)
  have eq : (∑ j ∈ range (n-1), if j=i then (0:ℝ) else alhVec j) =
      (∑ j ∈ range (n-1), alhVec j) - alhVec i := by
    rw [← sum_erase_eq_sub hi']
    rw [← sum_erase_add _ (fun j => if j=i then (0:ℝ) else alhVec j) hi']
    simp only [ite_true,add_zero]
    exact sum_congr rfl (fun j hj => ite_eq_right (mem_erase.mp hj).1)
  rw [eq]
  exact sub_le_sub sum (hi i)

theorem alhScale (n : ℕ) :
    ahQ n (ahPower n (3/4)) = ((n:ℝ)^(3/2:ℝ)) * ahQ n alhVec := by
  rw [ahQFin,ahQFin,mul_sum]
  refine sum_congr rfl fun k _ => ?_
  unfold ahPower alhVec
  rw [Real.div_rpow (by positivity) (by positivity), Real.div_rpow (by positivity) (by positivity)]
  rw [show (3/2:ℝ) = (3/4:ℝ) * (↑(2:ℕ):ℝ) by norm_num,Real.rpow_mul_natCast (by positivity)]
  ring

#print axioms alhQ
end Pairing.Work.Growth
