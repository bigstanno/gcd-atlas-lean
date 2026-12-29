import ANExact
noncomputable section
namespace Pairing.Work.Growth
open Finset
set_option maxHeartbeats 2100000
variable {n d e r g : ℕ} {a : ℝ}
private theorem anOldRow (n : ℕ) (f : ℕ → ℝ) :
    ahQ n f = ∑ i ∈ range (n-1), f i *
      (∑ j ∈ range (n-1), if j=i then (0:ℝ) else f j) := by
  unfold ahQ Study03.pairs
  refine sum_congr rfl fun i _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun j _ => ?_
  simp [eq_comm]

theorem anSquared {n : ℕ} {f : ℕ → ℝ} (hf : ∀ i, 0 ≤ f i) {c b : ℝ} (hc : 0 ≤ c)
    (h : ∀ i : ℕ, b ≤ c * (∑ j ∈ range (n-1), if j=i then (0:ℝ) else f j)) :
    (max b 0)^2 ≤ c^2 * ahQ n f := by
  have row (i : ℕ) : max b 0 ≤ c * (∑ j ∈ range (n-1), if j=i then (0:ℝ) else f j) := by
    refine max_le (h i) (mul_nonneg hc (sum_nonneg fun j _ => ?_))
    split
    · exact le_rfl
    · exact hf j
  have all : max b 0 ≤ c * ∑ i ∈ range (n-1), f i := by
    refine (row 0).trans (mul_le_mul_of_nonneg_left (sum_le_sum fun i _ => ?_) hc)
    split
    · exact hf i
    · exact le_rfl
  rw [anOldRow, sq (max b 0)]
  refine (mul_le_mul_of_nonneg_left all (le_max_right _ _)).trans ?_
  rw [mul_sum, mul_sum, mul_sum]
  refine sum_le_sum fun i _ => ?_
  exact (mul_le_mul_of_nonneg_right (row i) (mul_nonneg hc (hf i))).trans_eq (by ring)

/-- Keep the strict square of the estimated row when proving the sign. -/
theorem anPositive {w b : ℝ} (hn : 4 ≤ n) (hd : 1 ≤ d) (ap : 0 < a) (au : 2*a < 1)
    (wp : 0 ≤ w) (gap : (n:ℝ)^2 * (1-2*a)^2 ≤ ahPop n * (1-a)^4 * (1-(1-w^2)))
    (row : ∀ j : ℕ, b ≤ (d:ℝ)*(1-2*a) *
      (∑ i ∈ range (n-1), if i=j then (0:ℝ) else ahL n d a (2*a) i))
    (win : w*((n:ℝ)*ahB n a) < b) : 0 < afPart (n-1) a d := by
  have dp : (0:ℝ) < d := by exact_mod_cast hd
  have ua : 0 < 1-a := by linarith
  have cp : 0 < (d:ℝ)*(1-2*a) := mul_pos dp (sub_pos.mpr au)
  have x : (d:ℝ)^2 * ahQ n (ahX n d a) ≤ (n:ℝ)^2 / (1-a)^2 := by
    rw [le_div_iff₀ (by positivity)]
    linarith only [ahXHi hn hd ap au]
  have m := amLead hn ap au gap
  have v := mul_le_mul_of_nonneg_left x (mul_nonneg (sq_nonneg (1-2*a)) (ahVPos hn a))
  have h (i : ℕ) : 0 ≤ ahL n d a (2*a) i := by
    unfold ahL ahPower
    split <;> positivity
  have yp := anSquared h cp.le row
  have bp := ahBOne hn ap
  have strict := pow_lt_pow_left₀ (win.trans_le (le_max_left b 0))
    (by positivity : 0 ≤ w*((n:ℝ)*ahB n a)) (show (2:ℕ) ≠ 0 by decide)
  have gt : ahV n a * ahQ n (ahX n d a) < ahQ n (ahL n d a (2*a)) := by
    apply lt_of_mul_lt_mul_left _ (sq_nonneg ((d:ℝ)*(1-2*a)))
    unfold amMass ahLead at m
    linarith only [strict,yp,m,v]
  apply pos_of_mul_pos_right _ (show 0 ≤ ((n:ℝ)^a)^6 by positivity)
  rw [ahScale hn]
  exact mul_pos (afJPos ap hd) (sub_pos.mpr gt)

#print axioms anPositive
end Pairing.Work.Growth
