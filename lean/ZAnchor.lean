import ZConvex
noncomputable section
namespace Pairing.Work.Growth
open Board Finset Equiv Filter
open scoped Topology
set_option maxHeartbeats 3200000
set_option maxRecDepth 18000

variable {m n p : ℕ}

theorem zHalfUnit (hp : 0 < p) : Study03.unit3 p ^ (1/2:ℝ) = 1 / (2*(p:ℝ)) := by
  rw [← Real.sqrt_eq_rpow,Study03.unit3,Real.sqrt_div (by norm_num),Real.sqrt_one,
    Real.sqrt_sq (by positivity)]

theorem zIncomingSq (v : Fin m → ℝ) (pos : ∀ i, 0 ≤ v i)
    (h : ∑ i, v i ≤ 16) : Study03.total (fun i j => v i * v j) ≤ 16^2 := by
  have s := pow_le_pow_left₀ (sum_nonneg (s:=univ) (fun i _ => pos i)) h 2
  rw [sq (∑ i, v i),sum_mul] at s
  apply le_trans _ s
  apply sum_le_sum
  intro i _
  rw [mul_sum]
  refine sum_le_sum fun j _ => ?_
  unfold Study03.off
  split
  · exact mul_nonneg (pos _) (pos _)
  · exact le_rfl

theorem zHalfStart (hn : 4 ≤ n) (hp : 0 < p)
    (edge : Study03.total (m:=n-1) (fun i j => Arrival.kernel (1/2) i j) ≤
        4 * ((n-1:ℕ):ℝ) * (1+Real.log ((n-1:ℕ):ℝ)))
    (leg : ∑ i : Fin (n-1), Arrival.kernel (1/2) i (n-1) ≤ 16)
    (big : 4 * (1 + Real.log ((n-1:ℕ):ℝ)) * 16^2 * (2*(p:ℝ)) < 6 * (((n-1:ℕ):ℝ)-1)) :
    zNull n (Study03.unit3 p) (1/2) < 6 := by
  let m := n-1
  let v := fun i : Fin m => Arrival.kernel (1/2) i m
  let w := fun i j : Fin m => Arrival.kernel (1/2) i j
  let T := Study03.total (fun i j => v i * v j)
  have hm : 2 ≤ m := by unfold m; omega
  have mr : (2:ℝ) ≤ m := by exact_mod_cast hm
  have pm : 0 < (m:ℝ) := by linarith only [mr]
  have dm : 0 < (m:ℝ)-1 := by linarith only [mr]
  have vp (i : Fin m) : 0 ≤ v i := by
    unfold v
    rw [Halves.power]
    exact (Real.rpow_pos_of_pos (Study03.kn _ _) _).le
  have tp : 0 ≤ T := (pWeightsPos (1/2) hn).1.le
  have tl : T ≤ 16^2 := zIncomingSq v vp leg
  have el : Study03.total w / (m:ℝ) ≤ 4*(1+Real.log m) := by
    apply (div_le_iff₀ pm).mpr
    apply edge.trans
    change 4 * (m:ℝ) * (1+Real.log m) ≤ _
    exact le_of_eq (by ring)
  have ep : 0 ≤ 4*(1+Real.log m) := by
    have := Real.log_nonneg (show (1:ℝ) ≤ m by linarith only [mr])
    positivity
  have ub := mul_le_mul el tl tp ep
  unfold zNull
  rw [zHalfUnit hp,← sum_div,div_right_comm _ (1 / (2*(p:ℝ)))]
  unfold nShuffle
  rw [Study03.uniform hm]
  change Study03.total w / (m:ℝ) * (T / ((m:ℝ)-1)) / (1 / (2*(p:ℝ))) < 6
  rw [one_div,div_inv_eq_mul,← mul_div_assoc,div_mul_eq_mul_div,div_lt_iff₀ dm]
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right ub (by positivity)) big

#print axioms zHalfUnit
#print axioms zIncomingSq
#print axioms zHalfStart
end Pairing.Work.Growth
