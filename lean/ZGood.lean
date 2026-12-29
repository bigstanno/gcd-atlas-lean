import ZConvex
noncomputable section
namespace Pairing.Work.Growth
open Board Finset Equiv Filter
open scoped Topology
set_option maxHeartbeats 3200000
set_option maxRecDepth 18000

theorem zGood {n : ℕ} (hn : 145 ≤ n) (g : Study03.Good n) :
    zNull n (Study03.unit3 (Study03.ell n)) 1 < 2 * (Study03.mult n:ℝ) := by
  have a := Study03.crossP (show 2≤n-1 by omega)
  have b : Arrival.cross (n-1) (Study03.V (n-1)) ≤ Study03.massV n ^ 2 :=
    sub_le_self _ (sum_nonneg fun _ _ => sq_nonneg _)
  have p : 0 < (n:ℝ)-2 := by
    have : (145:ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have q : 0 < (Study03.ell n:ℝ) := by
    exact_mod_cast (show 0 < Study03.ell n by have := Study03.ellB hn; omega)
  have v : 0 < Study03.unit3 (Study03.ell n) := by unfold Study03.unit3; positivity
  rw [zNullOne,div_lt_iff₀ v]
  unfold Study03.permutationMean
  rw [Study03.averageQ (by omega)]
  unfold Study03.expected
  rw [show ((n-1:ℕ):ℝ)-1 = n-2 by rw [Nat.cast_sub (by omega : 1≤n)];push_cast;ring]
  refine lt_of_le_of_lt (mul_le_mul (Study03.mean_upper _) (div_le_div_of_nonneg_right b p.le)
    (div_pos a p).le (by norm_num)) ?_
  unfold Study03.unit3
  unfold Study03.Good at g
  field_simp
  nlinarith only [g]

#print axioms zGood
end Pairing.Work.Growth
