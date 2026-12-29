import ZGood
noncomputable section
namespace Pairing.Work.Growth
open Board Finset Equiv Filter
open scoped Topology
set_option maxHeartbeats 3200000
set_option maxRecDepth 18000


theorem zEstimate {n l : ℕ} {t : ℝ} (hn : 4 ≤ n) (lp : 0 < l) (mass : Study03.massV n ≤ t)
    (small : (l:ℝ)^2 * t^2 < (n:ℝ)-2) : zNull n (Study03.unit3 l) 1 < 8 := by
  have m : 0 ≤ Study03.massV n := by
    unfold Study03.massV Study03.V
    exact sum_nonneg fun i _ => (Study03.kn i (n-1)).le
  have g := lt_of_le_of_lt (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ m mass 2)
    (sq_nonneg (l:ℝ))) small
  have a := Study03.crossP (show 2≤n-1 by omega)
  have b : Arrival.cross (n-1) (Study03.V (n-1)) ≤ Study03.massV n ^ 2 :=
    sub_le_self _ (sum_nonneg fun _ _ => sq_nonneg _)
  have p : 0 < (n:ℝ)-2 := by
    have : (4:ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have q : 0 < (l:ℝ) := by exact_mod_cast lp
  have v : 0 < Study03.unit3 l := by unfold Study03.unit3; positivity
  rw [zNullOne,div_lt_iff₀ v]
  unfold Study03.permutationMean
  rw [Study03.averageQ (by omega)]
  unfold Study03.expected
  rw [show ((n-1:ℕ):ℝ)-1 = n-2 by rw [Nat.cast_sub (by omega : 1≤n)];push_cast;ring]
  refine lt_of_le_of_lt (mul_le_mul (Study03.mean_upper _) (div_le_div_of_nonneg_right b p.le)
    (div_pos a p).le (by norm_num)) ?_
  unfold Study03.unit3
  field_simp
  nlinarith only [g]

#print axioms zEstimate
end Pairing.Work.Growth
