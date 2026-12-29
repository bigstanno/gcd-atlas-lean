import AVMBase
noncomputable section
namespace Pairing.Work.Growth
open Finset Board Filter
open scoped Topology
set_option maxHeartbeats 3000000
variable {m n p q : ℕ} {a : ℝ}
private theorem avuHighSix (hn : 4 ≤ n) : aoHighA n (2/5) ≤ 6 := by
  have eq : Icc 1 (n-1) = insert 1 (Icc 2 (n-1)) := by
    ext d
    rw [mem_insert,mem_Icc,mem_Icc]
    omega
  have h := aoTail (m:=n-1) (by norm_num : (0:ℝ)<2/5) (by norm_num) (by decide : 1 ≤ 1)
  rw [aoHighA,eq,sum_insert (by simp)]
  norm_num at h ⊢
  linarith only [h]

private theorem avuHighLog (hn : 4 ≤ n) : aoHighA n (1/2) ≤ 1+Real.log n := by
  refine le_trans ?_ (aoHarmonic (show 1 ≤ n by omega))
  have sub : Icc 1 (n-1) ⊆ Icc 1 n := Icc_subset_Icc le_rfl (Nat.sub_le _ _)
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (f:=fun d : ℕ => (1:ℝ)/d)
    sub (fun _ _ _ => by positivity))
  refine sum_le_sum fun d hd => ?_
  have dp : 0 < d := (mem_Icc.mp hd).1
  rw [show (2:ℝ)*(1/2)=1 by norm_num, Real.rpow_one]
  exact le_of_eq (by field_simp)

private theorem avuAB {A B : ℝ} (hn : 4 ≤ n) (ha : 0 < a)
    (u : aoHighA n a ≤ A) (v : ahB n a ≤ B) :
    (ahB n a)^2*aoHighA n a ≤ B^2*A := by
  have nn : 0 ≤ aoHighA n a := sum_nonneg fun _ _ => by positivity
  exact mul_le_mul (pow_le_pow_left₀ (zero_le_one.trans (ahBOne hn ha)) v 2) u nn
    (sq_nonneg _)


theorem avmInflate {h : ℝ} (ha : 0 < a) (hq : q.Prime) (big : 6 < q)
    (fee : 1 ≤ (h-1)*(q:ℝ)^(1-2*a)) : ahB (6*q) a ≤ ahB 6 a * h := by
  have qp : (0:ℝ) < q := by exact_mod_cast hq.pos
  rw [avmB ha hq big]
  apply mul_le_mul_of_nonneg_left _ (zero_le_one.trans (ahBOne (by decide) ha))
  rw [← le_sub_iff_add_le' ,div_le_iff₀ qp]
  have t := mul_le_mul_of_nonneg_right fee (show 0 ≤ (q:ℝ)^(2*a) by positivity)
  rw [mul_assoc, ← Real.rpow_add qp,sub_add_cancel, Real.rpow_one] at t
  linarith only [t]

private theorem avuLeft (hq : q.Prime) (big : 25000 ≤ q) :
    let n := 6*q
    aoNull n (2/5) < 24*(n:ℝ)*(n:ℝ)^(2/5:ℝ) := by
  intro n
  have size : 150000 ≤ n := by unfold n; omega
  have sz : (150000:ℝ) ≤ n := by exact_mod_cast size
  have qh : (25000:ℝ) ≤ q := by exact_mod_cast big
  have inf := avmInflate (h:=8/7) (by norm_num : (0:ℝ)<2/5) hq (by omega) (by
    have rt := amRoot (by linarith : (1:ℝ) ≤ q) (by norm_num : (0:ℝ) ≤ 7)
      1 5 (by decide) (by norm_num; linarith) (by norm_num : (↑(1:ℕ):ℝ)/↑(5:ℕ) ≤ 1-2*(2/5))
    linarith only [rt])
  have two : (2:ℝ)^(2*(2/5:ℝ)) ≤ 7/4 := by
    apply (pow_le_pow_iff_left₀ (by positivity) (by norm_num) (by decide : (5:ℕ) ≠ 0)).mp
    rw [← Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2)]
    norm_num
  have three : (3:ℝ)^(2*(2/5:ℝ)) ≤ 5/2 := by
    apply (pow_le_pow_iff_left₀ (by positivity) (by norm_num) (by decide : (5:ℕ) ≠ 0)).mp
    rw [← Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 3)]
    norm_num
  have ub : ahB n (2/5) ≤ 33/14 := by
    rw [avmSix (by norm_num)] at inf
    unfold n
    linarith only [inf,two,three,mul_le_mul two three (by positivity) (by norm_num)]
  have rt := amRoot (by linarith : (1:ℝ) ≤ n) (by norm_num : (0:ℝ) ≤ 54/5)
      1 5 (by decide) (by norm_num; linarith) (by norm_num : (↑(1:ℕ):ℝ)/↑(5:ℕ) ≤ 3*(2/5)-1)
  refine arNullEndpoint (by norm_num) (by omega) (by norm_num) (by norm_num)
    ((avuAB (by omega) (by norm_num) (avuHighSix (by omega)) ub).trans_lt ?_)
  linarith only [rt]

private theorem avuRight (hq : q.Prime) (big : 25000 ≤ q) :
    let n := 6*q
    aoNull n (1/2) < 24*(n:ℝ)*(n:ℝ)^(1/2:ℝ) := by
  intro n
  have size : 150000 ≤ n := by unfold n; omega
  have sz : (150000:ℝ) ≤ n := by exact_mod_cast size
  have np : (0:ℝ) < n := by linarith
  have inf := avmInflate (h:=2) (by norm_num : (0:ℝ)<1/2) hq (by omega) (by norm_num)
  have ub : ahB n (1/2) ≤ 5 := by
    rw [avmSix (by norm_num)] at inf
    norm_num at inf
    exact inf
  have rt : 380 ≤ (n:ℝ)^(1/2:ℝ) := by
    rw [← Real.sqrt_eq_rpow]
    exact Real.le_sqrt_of_sq_le (le_trans (by norm_num) sz)
  have t := Real.log_le_sub_one_of_pos (by positivity : 0 < (n:ℝ)^(1/2:ℝ)/2^9)
  rw [Real.log_div (by positivity) (by positivity),Real.log_rpow np,Real.log_pow] at t
  push_cast at t
  refine arNullEndpoint (by norm_num) (by omega) (by norm_num) le_rfl
    ((avuAB (by omega) (by norm_num) (avuHighLog (by omega)) ub).trans_lt ?_)
  rw [show 3*(1/2:ℝ)-1=1/2 by norm_num]
  linarith only [rt,t,Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]

private theorem avuCore {x : ℝ} (big : 150000 ≤ x) (lo : 2/5 ≤ a) :
    24*x^(1-3*a) ≤ atObs (2*3) a := by
  refine le_trans ?_ (attObs (by decide : 0 < 2*3) (by linarith))
  let y := (↑(2*3:ℕ):ℝ)
  let u := y^(1/4:ℝ)
  have yp : 0 < y := by unfold y; norm_num
  have up : 0 < u := by unfold u; positivity
  have xp : 0 < x := by linarith
  have sp : 0 < y^2 := by positivity
  have b : 24/5 ≤ (ahQ (2*3) (atrF (2*3))+68/100*ahQ (2*3) (atrE (2*3)))/u^2 := by
    have ul : 31/20 ≤ u := by
      apply (pow_le_pow_iff_left₀ (by norm_num) up.le (by decide : (4:ℕ) ≠ 0)).mp
      unfold u
      rw [← Real.rpow_mul_natCast yp.le]
      unfold y
      norm_num
    rw [le_div_iff₀ (by positivity)]
    linarith only [mul_le_mul_of_nonneg_right ul (sq_nonneg u),
      show (109/5)*u^3 ≤ (687/100)*(ahQ (2*3) (atrF (2*3))+68/100*ahQ (2*3) (atrE (2*3))) from
        atsEndpoints Nat.prime_three le_rfl (by decide),sq_nonneg u]
  have ratio : 3125 ≤ x/y^2 := by
    rw [le_div_iff₀ sp]
    unfold y
    push_cast
    linarith
  have rt := amRoot (by linarith : (1:ℝ) ≤ x/y^2) (by norm_num : (0:ℝ) ≤ 5)
      1 5 (by decide) (by norm_num; linarith) (by norm_num : (↑(1:ℕ):ℝ)/↑(5:ℕ) ≤ 1/5)
  have cmp := Real.rpow_le_rpow_of_exponent_le (by linarith : 1 ≤ x/y^2)
    (by linarith : 1-3*a ≤ -(1/5))
  rw [Real.rpow_neg (by positivity),Real.div_rpow xp.le sp.le] at cmp
  have h := cmp.trans (by simpa only [one_div] using one_div_le_one_div_of_le (by norm_num) rt : ( (x / y^2)^(1/5:ℝ) )⁻¹ ≤ 1/5)
  rw [div_le_iff₀ (by positivity)] at h
  change 24*x^(1-3*a) ≤ (y^2)^(1-3*a)*((ahQ (2*3) (atrF (2*3))+68/100*ahQ (2*3) (atrE (2*3)))/u^2)
  linarith only [h,mul_le_mul_of_nonneg_left b (show 0 ≤ (y^2)^(1-3*a) by positivity)]

theorem avuUpper (hq : q.Prime) (big : 25000 ≤ q) (lo : 2/5 ≤ a) (hi : a ≤ 1/2) :
    1 < nScore a (2*(3*q)) := by
  refine atOfCore Nat.prime_three.pos hq.pos (by omega) ?_
  rw [← mul_assoc]
  let n := 6*q
  have sz : 150000 ≤ n := by unfold n; omega
  have np : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have b := avuCore (by exact_mod_cast sz : (150000:ℝ) ≤ n) lo
  have h := arInterpolate (show 4 ≤ n by omega) (avuLeft hq big) (avuRight hq big) lo hi
  apply lt_of_mul_lt_mul_left _ (show 0 ≤ ((n:ℝ)^a)^4 by positivity)
  refine lt_of_le_of_lt (atCost (show 4 ≤ n by omega) (by linarith : 0 < a)) ?_
  refine h.trans_le ?_
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left b (show 0 ≤ ((n:ℝ)^a)^4 by positivity))
  rw [mul_left_comm _ (24:ℝ),← Real.rpow_mul_natCast np.le,← Real.rpow_add np,
    show a*(↑(4:ℕ):ℝ)+(1-3*a)=1+a by push_cast; ring, Real.rpow_add np,Real.rpow_one,mul_assoc]

#print axioms avuUpper

end Pairing.Work.Growth
