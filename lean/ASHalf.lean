import ARMain
noncomputable section
namespace Pairing.Work.Growth
open Board Finset Equiv Filter
open scoped Topology
set_option maxHeartbeats 3200000
set_option maxRecDepth 18000

variable {m n p : ℕ}

theorem asIncomingSq (v : Fin m → ℝ) (pos : ∀ i, 0 ≤ v i)
    (h : ∑ i, v i ≤ 12) : Study03.total (fun i j => v i * v j) ≤ 12^2 := by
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

theorem asHalfStart (hn : 4 ≤ n) (hp : 0 < p)
    (edge : Study03.total (m:=n-1) (fun i j => Arrival.kernel (1/2) i j) ≤
        4 * ((n-1:ℕ):ℝ) * (1+Real.log ((n-1:ℕ):ℝ)))
    (leg : ∑ i : Fin (n-1), Arrival.kernel (1/2) i (n-1) ≤ 12)
    (big : 4 * (1 + Real.log ((n-1:ℕ):ℝ)) * 12^2 * (2*(p:ℝ)) < 6 * (((n-1:ℕ):ℝ)-1)) :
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
  have tl : T ≤ 12^2 := asIncomingSq v vp leg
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

theorem asHalfRange {m p q : ℕ} (pp : 3 ≤ p) (le : p ≤ q) (large : 1664 ≤ q)
    (em : m+1 = 2*(p*q)) :
    4 * (1 + Real.log m) * 12^2 * (2*(p:ℝ)) < 6 * ((m:ℝ)-1) := by
  have hg : (1664:ℝ) ≤ q := by exact_mod_cast large
  have pg : (3:ℝ) ≤ p := by exact_mod_cast pp
  have l : (p:ℝ) ≤ q := by exact_mod_cast le
  have eq : (m:ℝ)+1 = 2*((p:ℝ)*q) := by exact_mod_cast em
  have mq : 0 < m := by have := Nat.le_mul_of_pos_right p (by omega : 0 < q); omega
  have q0 : 0 < (q:ℝ) := by positivity
  have ml : Real.log m ≤ Real.log (2*((q:ℝ)*q)) :=
    Real.log_le_log (by positivity) (by linarith only [eq,mul_le_mul_of_nonneg_right l q0.le])
  rw [Real.log_mul (by norm_num) (by positivity),Real.log_mul q0.ne' q0.ne'] at ml
  have u := Real.log_le_sub_one_of_pos (show 0 < (q:ℝ)/2048 by positivity)
  rw [Real.log_div q0.ne' (by norm_num)] at u
  have lg : Real.log 2048 = 11*Real.log 2 := by
    rw [show (2048:ℝ) = 2^(11:ℕ) by norm_num,Real.log_pow]
    norm_num
  have top : 1 + Real.log m ≤ (q:ℝ) / 100 := by
    linarith only [u,ml,lg,Real.log_two_lt_d9,hg]
  linarith only [eq,mul_le_mul_of_nonneg_right top (show 0 ≤ (p:ℝ) by positivity),
    mul_le_mul pg hg (by norm_num) (by positivity)]

theorem asHalfLeg {q : ℕ} (hp : p.Prime) (hq : q.Prime) (pg : 3 ≤ p) (le : p ≤ q) :
    ∑ i : Fin (2*(p*q)-1), Arrival.kernel (1/2) i (2*(p*q)-1) ≤ 12 := by
  let n := 2*(p*q)
  have hn : 4 ≤ n := by have := Nat.mul_le_mul pg (pg.trans le); unfold n; omega
  have np : 0 < (n:ℝ) := Nat.cast_pos.mpr (by omega)
  have ub : ahB n (1/2) ≤ 6 := by
    have r := aoWideRateSum hp hq pg le (by norm_num : (0:ℝ)<1/2) le_rfl
    simp only [anRate,show (2:ℝ)*(1/2)=1 by norm_num,Real.rpow_one] at r
    exact r
  have h := ahLHi hn (by norm_num : (0:ℝ)<1/2) (by norm_num)
  have sq : ((n:ℝ)^(1/2:ℝ))^2 = n := by
    rw [← Real.rpow_mul_natCast np.le,show (1/2:ℝ)*↑(2:ℕ)=1 by norm_num,Real.rpow_one]
  simp only [ahVeq hn,sq,← mul_sum] at h
  change ∑ i : Fin (n-1), Arrival.kernel (1/2) i (n-1) ≤ 12
  rw [Fin.sum_univ_eq_sum_range (fun i => Arrival.kernel (1/2) i (n-1))]
  apply le_of_mul_le_mul_left _ np
  linarith only [h,mul_le_mul_of_nonneg_left ub np.le]

theorem asHalfPair {q : ℕ} (hp : p.Prime) (hq : q.Prime) (pg : 3 ≤ p) (le : p ≤ q)
    (big : 1664 ≤ q) : ∃ v, ZShape (2*(p*q)) (1/2) v := by
  have pq := Nat.le_mul_of_pos_left q hp.pos
  have hn : 4 ≤ 2*(p*q) := by omega
  exact zPairFrom hp hq pg le (by norm_num) (asHalfStart hn hp.pos (zEdgeHalf (by omega))
    (asHalfLeg hp hq pg le) (asHalfRange pg le big (by omega)))

#print axioms asHalfPair
end Pairing.Work.Growth
