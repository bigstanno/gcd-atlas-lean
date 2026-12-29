import ASMain
noncomputable section
namespace Pairing.Work.Growth
open Finset
set_option maxHeartbeats 2200000
variable {m n : ℕ} {a : ℝ}

private theorem atpUnit (ha : 0 < a) (i j : ℕ) :
    Arrival.kernel a i j ≤ 1 := by
  rw [Halves.power]
  apply Real.rpow_le_one (Study03.kn _ _).le _ ha.le
  rw [Study03.kernelValue,div_le_one (mul_pos (Arrival.sizePos i) (Arrival.sizePos j)),
      ← Arrival.castSize,← Arrival.castSize,sq]
  exact_mod_cast Nat.mul_le_mul (Nat.gcd_le_left _ (Nat.succ_pos _))
    (Nat.gcd_le_right _ (Nat.succ_pos _))

private theorem atpPos (a : ℝ) (i j : ℕ) : 0 < Arrival.kernel a i j := by
  rw [Halves.power]
  exact Real.rpow_pos_of_pos (Study03.kn _ _) _

private theorem atpTwenty (ha : 0 < a) :
    (∑ k ∈ acPairs (6-1), aeW a k * aeV a k) ≤ 20 := by
  refine le_trans (b:=∑ _k ∈ acPairs (6-1), (1:ℝ)) (sum_le_sum ?_) ?_
  · intro k _
    unfold aeW aeV
    refine (mul_le_of_le_one_left
      (mul_nonneg (atpPos _ _ _).le (atpPos _ _ _).le) (atpUnit ha _ _)).trans ?_
    exact (mul_le_of_le_one_left (atpPos _ _ _).le (atpUnit ha _ _)).trans (atpUnit ha _ _)
  · rw [sum_const,nsmul_eq_mul,aeCard]
    norm_num

private theorem atpMeanFloor (hm : 2 ≤ m) (ha : 0 < a) :
    ((acPairs m).card:ℝ) * Real.exp (-(6*a*abLog m)) ≤
      (∑ k ∈ acPairs m, aeW a k) * aeAvg (acPairs m) (aeV a) := by
  have w : ((acPairs m).card:ℝ) * Real.exp (-(2*a*abLog m)) ≤
      ∑ k ∈ acPairs m, aeW a k := by
    rw [← nsmul_eq_mul,← sum_const]
    apply sum_le_sum
    intro k _
    rw [aeW,← aeKernelExp,Real.exp_le_exp]
    have h := mul_nonneg ha.le (aeXPos k)
    unfold aeX at h
    linarith only [h]
  have v : Real.exp (-(4*a*abLog m)) ≤ aeAvg (acPairs m) (aeV a) := by
    refine le_trans (aeConst (aeNE hm) _).symm.le (aeMono ?_)
    intro k _
    rw [aeV,← aeKernelExp a k.1 m,← aeKernelExp a k.2 m,← Real.exp_add,Real.exp_le_exp]
    have h := mul_nonneg ha.le (aeYPos k)
    unfold aeY at h
    linarith only [h]
  have wp := le_trans (by positivity) w
  have e := mul_le_mul w v (Real.exp_pos _).le wp
  rw [mul_assoc,← Real.exp_add,show -(2*a*abLog m) + -(4*a*abLog m) =
    -(6*a*abLog m) by ring] at e
  exact e

private theorem atpPopulation (size : 500 ≤ n) (hi : a ≤ 1/4) :
    20 < ((acPairs (n-1)).card:ℝ) * Real.exp (-(6*a*abLog (n-1))) := by
  have sz : (500:ℝ) ≤ n := by exact_mod_cast size
  have np : (0:ℝ) < n := by linarith
  rw [aeCard,abLog,Nat.sub_add_cancel (show 1 ≤ n by omega),
    Real.exp_neg,← div_eq_mul_inv,lt_div_iff₀ (Real.exp_pos _),
    mul_comm (6*a),← Real.rpow_def_of_pos np,Nat.cast_sub (by omega : 1 ≤ n),Nat.cast_one]
  have rt : 22 ≤ (n:ℝ)^(1/2:ℝ) := by
    rw [← Real.sqrt_eq_rpow]
    exact Real.le_sqrt_of_sq_le (le_trans (by norm_num) sz)
  have cmp : (n:ℝ)^(6*a) ≤ (n:ℝ)^(3/2:ℝ) :=
    Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
  have cap := mul_le_mul_of_nonneg_left rt (show (0:ℝ) ≤ (n:ℝ)^(3/2:ℝ) by positivity)
  rw [← Real.rpow_add np,show (3/2:ℝ)+1/2=2 by norm_num,Real.rpow_two] at cap
  linarith only [cap,cmp,sz,mul_nonneg np.le (sub_nonneg.mpr sz)]

/-- Five exceptional old labels support twenty ordered triangles. On the
lower quarter of the exponent axis, their whole within-group contribution
is smaller than the independent baseline of every graph of this size. -/
theorem atpWeak (size : 500 ≤ n) (ha : 0 < a) (hi : a ≤ 1/4) :
    (∑ k ∈ acPairs (6-1), aeW a k * aeV a k) <
      (∑ k ∈ acPairs (n-1), aeW a k) * aeAvg (acPairs (n-1)) (aeV a) := by
  exact (atpTwenty ha).trans_lt ((atpPopulation size hi).trans_le
    (atpMeanFloor (by omega) ha))

#print axioms atpWeak
end Pairing.Work.Growth
