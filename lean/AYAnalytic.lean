import AYCost

noncomputable section
namespace Pairing.Work.Growth.Dichotomy.Tail
open Finset Real Board
open scoped Classical

variable {m n : ℕ}

theorem suppress {x R H a : ℝ} (hx : 0 < x) (r : 2 ≤ R)
    (h : 1 < H) (ha : (R+1) * log H ≤ a) (gap : (R+1)*x ≤ R) :
    x^a ≤ 1/H := by
  have rp : 0 < R+1 := by linarith
  have hp : 0 < H := by linarith
  have lg : 0 < log H := log_pos h
  have ap : 0 < a := (mul_pos rp lg).trans_le ha
  have l := Real.log_le_sub_one_of_pos hx
  have base : (R+1)*log x ≤ -1 := by nlinarith [mul_le_mul_of_nonneg_left l rp.le]
  have up : log x*a ≤ -log H := by
    apply le_of_mul_le_mul_left _ rp
    rw [←mul_assoc, mul_neg]
    linarith only [mul_le_mul_of_nonneg_right base ap.le,ha]
  rw [Real.rpow_def_of_pos hx,one_div,← Real.exp_log hp,← Real.exp_neg]
  exact Real.exp_le_exp.mpr up

/-- Threshold for bounded ratios of two finite lists. C is the number of
    maximizers of the second list, possibly greater than one. -/
theorem control {A W V C y : ℝ} (hy : 3 ≤ y) (hc : 1 ≤ C)
    (ww : W ≤ y + y*(y-1) * (1/(4*y))) (vv : V ≤ C + y*(y-1) * (1/(4*y)))
    (aa : C ≤ A) (wp : 0 < W) (vp : 0 < V) :
    1 < (A/V)/(W/(y*(y-1))) := by
  have yp : 0 < y := by linarith
  have mp : 0 < y*(y-1) := mul_pos yp (by linarith)
  have e : y*(y-1) * (1/(4*y)) = (y-1)/4 := by field_simp
  rw [e] at ww vv
  have w : W ≤ 5*y/4 := by linarith
  have v : V ≤ C*((y+3)/4) := by nlinarith
  have z : (5*y/4)*((y+3)/4) < y*(y-1) := by nlinarith
  have cc : 0 < C := by linarith
  rw [one_lt_div (div_pos wp mp),div_lt_div_iff₀ mp vp]
  calc
    W * V ≤ (5*y/4)*(C*((y+3)/4)) := mul_le_mul w v vp.le (by positivity)
    _ = C * (5*y/4*((y+3)/4)) := by ring
    _ < C * (y*(y-1)) := mul_lt_mul_of_pos_left z cc
    _ ≤ A * (y*(y-1)) := mul_le_mul_of_nonneg_right aa mp.le

private theorem cancelScales (A W V M w v : ℝ) (hw : w ≠ 0) (hv : v ≠ 0) :
    (A/(w*v))/(V/v)/((W/w)/M) = (A/V)/(W/M) := by
  have swap (x y z : ℝ) : x/y/z = x/z/y := by rw [div_div, div_div, mul_comm]
  rw [← div_div, div_div_div_cancel_right₀ hv, swap W w M, swap A w V,
    div_div_div_cancel_right₀ hw]

/-- Same two rescalings as AXLimit.scaledId, using the original score. -/
theorem normalized (hn : 4 ≤ n) (b : ℝ) (hb : 0 < b) (a : ℝ) :
    let k := n-1
    let W := fun i : Fin k × Fin k => (aeW 1 i / (1/2:ℝ))^a
    let V := fun i : Fin k × Fin k => (aeV 1 i / b)^a
    ((∑ i ∈ acPairs k, W i * V i) / (∑ i ∈ acPairs k, V i)) /
      ((∑ i ∈ acPairs k, W i) / ((k:ℝ)*(k-1))) = nScore a n := by
  dsimp only
  have w (i : Fin (n-1) × Fin (n-1)) : (aeW 1 i / (1/2:ℝ))^a = aeW a i / (1/2:ℝ)^a := by
    unfold aeW
    rw [div_rpow (Study03.kn _ _).le (by norm_num : 0 ≤ (1/2:ℝ)),Halves.power a]
  have v (i : Fin (n-1) × Fin (n-1)) : (aeV 1 i / b)^a = aeV a i / b^a := by
    unfold aeV
    rw [div_rpow (mul_pos (Study03.kn _ _) (Study03.kn _ _)).le hb.le,
      mul_rpow (Study03.kn _ _).le (Study03.kn _ _).le,Halves.power a,Halves.power a]
  simp only [w,v,div_mul_div_comm,←Finset.sum_div]
  rw [cancelScales _ _ _ _ _ _ (rpow_pos_of_pos (by norm_num) a).ne'
    (rpow_pos_of_pos hb a).ne',pIdentity a hn]
  simp only [aeW,aeV,← aeSum]

#print axioms normalized
end Pairing.Work.Growth.Dichotomy.Tail
