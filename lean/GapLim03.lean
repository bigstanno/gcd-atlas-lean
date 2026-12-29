import Gap03
open Atlas Arrival Filter Set
open scoped Topology
noncomputable section
namespace Study03
set_option maxHeartbeats 2400000

lemma envelopeLim : Tendsto (fun n : ℕ => envelopeT n / n) atTop (𝓝 0) := by
  let x (n : ℕ) := Real.sqrt (Real.sqrt n)
  have top : Tendsto x atTop atTop :=
    Real.tendsto_sqrt_atTop.comp (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
  have h : Tendsto (fun n => logB n / x n) atTop (𝓝 0) := by
    have a := (tendsto_const_nhds (x:=(1:ℝ))).div_atTop top
    have b := (Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp top).const_mul 4
    have t := a.add b
    rw [mul_zero,zero_add] at t
    apply t.congr'
    filter_upwards with n
    simp only [Function.comp_apply,id_eq,x,logB,Real.log_sqrt (Real.sqrt_nonneg _),
      Real.log_sqrt (Nat.cast_nonneg n)]
    ring
  have u := ((h.pow 4).const_mul 9).add ((h.pow 2).const_mul 3)
  norm_num at u
  apply u.congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  have a : x n ^ 2 = Real.sqrt n := Real.sq_sqrt (Real.sqrt_nonneg _)
  have b : x n ^ 4 = n := by rw [show 4=2*2 by decide,pow_mul,a,Real.sq_sqrt (by positivity)]
  rw [div_pow,div_pow,b,a,envelopeT,add_div,mul_div_assoc,mul_div_assoc]
  have c := Real.sq_sqrt (Nat.cast_nonneg (α:=ℝ) n)
  field_simp
  nlinarith only [congrArg (· * (logB n)^2) c]

lemma gapBound {n : ℕ} (hn : 145 ≤ n) (nr : ¬ rev n) :
    1 / Study03.ratio n ≤ 8 * (envelopeT n / n) := by
  have p := expected_pos (show 2 ≤ n-1 by omega)
  have b : (145:ℝ) ≤ n := by exact_mod_cast hn
  have a : 0 < (n:ℝ)-2 := by linarith
  have l : 0 < (ell n:ℝ) := by exact_mod_cast (show 0 < ell n by have := ellB hn;omega)
  have w : 1 / (2*(ell n:ℝ)^2) ≤ observed (n-1) := by
    apply le_trans _ (witness hn)
    unfold mult unit3
    split <;> push_cast <;> field_simp <;> norm_num
  have op : 0 < observed (n-1) := lt_of_lt_of_le (by positivity) w
  have x : 0 < T n := crossP (by omega)
  have y : expected (n-1) ≤ 2*(T n / ((n:ℝ)-2)) := by
    unfold expected
    rw [show ((n-1:ℕ):ℝ)-1 = n-2 by rw [Nat.cast_sub (by omega : 1≤n)];push_cast;ring]
    exact mul_le_mul_of_nonneg_right (mean_upper _) (div_pos x a).le
  rw [Study03.ratio,one_div,inv_div]
  have e : 0 ≤ envelopeT n := by unfold envelopeT;positivity
  apply le_trans (div_le_div_of_nonneg_right y op.le)
  apply le_trans (div_le_div_of_nonneg_left (by positivity : 0 ≤ 2*(T n / ((n:ℝ)-2))) (by positivity) w)
  have np : 0<(n:ℝ) := by positivity
  field_simp
  nlinarith only [mul_le_mul_of_nonneg_right (Tbound hn nr) np.le,
    mul_le_mul_of_nonneg_right (show (n:ℝ) ≤ 2*(n-2:ℝ) by linarith) e]
#print axioms gapBound
end Study03
