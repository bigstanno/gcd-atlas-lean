import ARMain
noncomputable section
namespace Pairing.Work.Growth
set_option maxHeartbeats 2900000

/-- The exact difference (1-a)^4-(1-2a)^2 is (2-4a+a^2)a^2.
Keep 2-4a for the lower bands, and use 4/5000000 for the finite
population error. -/
private theorem atlGap {a e : ℝ}
    (he : (e+1/1250000)*(1-a)^4 ≤ (2-4*a)*a^2) :
    (1-2*a)^2 ≤ (1-e-1/1250000)*(1-a)^4 := by
  linarith only [he,sq_nonneg (a^2)]

private theorem atlLift {x a e l : ℝ} (hx : 5000000 ≤ x) (hi : a ≤ 1/4) (ep : 0 ≤ e)
    (bound : l ≤ e)
    (gap : (1-2*a)^2 ≤ (1-e-1/1250000)*(1-a)^4) :
    x^2 * (1-2*a)^2 < (x-1)*(x-2)*(1-a)^4 * (1-l) := by
  have xp : 0 < x := by linarith
  have ap : 0 < 1-a := by linarith
  have h : x^2*(1-e-1/1250000) < (x-1)*(x-2)*(1-e) := by
    have v := mul_pos xp (show 0 < x-3*1250000 by linarith)
    have t := mul_nonneg (show 0 ≤ 3*x-2 by linarith) ep
    linarith only [v,t]
  have t : 0 ≤ (x-1)*(x-2)*(1-a)^4 :=
    mul_nonneg (mul_nonneg (by linarith) (by linarith)) (by positivity)
  refine (mul_le_mul_of_nonneg_left gap (sq_nonneg x)).trans_lt ?_
  refine lt_of_lt_of_le ?_ (mul_le_mul_of_nonneg_left
    (sub_le_sub (le_refl 1) bound) t)
  linarith only [mul_lt_mul_of_pos_right h (pow_pos ap 4)]

/-- Uniform margin, with a free bound on the scaled error. -/
theorem atlLead {n : ℕ} {a l e : ℝ} (size : 5000000 ≤ n)
    (ha : 0 < a) (hi : a ≤ 1/4)
    (ep : 0 ≤ e) (lp : 0 ≤ l) (error : (n:ℝ)^(2*a)*l/n ≤ e)
    (gap : (e+1/1250000)*(1-a)^4 ≤ (2-4*a)*a^2) :
    l * (((n:ℝ)*ahB n a)*(n:ℝ)^(2*a)) < ahLead n a := by
  have hn : 4 ≤ n := by omega
  have au : 2*a < 1 := by linarith
  have sz : (5000000:ℝ) ≤ n := by exact_mod_cast size
  have h := atlLift sz hi ep error (atlGap gap)
  let N := (n:ℝ)
  let b := N * ahB n a
  have np : 0 < N := Nat.cast_pos.mpr (by omega)
  have bn : N ≤ b := le_mul_of_one_le_right np.le (ahBOne hn ha)
  have bp := np.trans_le bn
  have ua : 0 < 1-a := by linarith
  have mp := ahPopPos hn
  have v : ahV n a * ahPop n * (1-a)^2 ≤ b^2 := by
    rw [ahV,div_mul_cancel₀ _ mp.ne',mul_comm]
    exact ahVHi hn ha au
  have h1 : (1-2*a)^2 * ahV n a * (N^2 / (1-a)^2) <
      b^2 * (1 - N^(2*a)*l/N) := by
    apply lt_of_mul_lt_mul_right _ (show 0 ≤ ahPop n * (1-a)^4 by positivity)
    have h2 := mul_le_mul_of_nonneg_right v (show 0 ≤ N^2 * (1-2*a)^2 by positivity)
    have h3 : N^2 * (1-2*a)^2 < ahPop n * (1-a)^4 * (1-N^(2*a)*l/N) := h
    calc
      _ = ahV n a * ahPop n * (1-a)^2 * (N^2 * (1-2*a)^2) := by field_simp
      _ ≤ _ := h2
      _ < _ := by linarith only [mul_lt_mul_of_pos_left h3 (pow_pos bp 2)]
  have h4 : l * (b*N^(2*a)) ≤ b^2 * (N^(2*a)*l/N) := by
    rw [← mul_div_assoc,le_div_iff₀ np]
    linarith only [mul_le_mul_of_nonneg_right bn
      (show 0 ≤ b*N^(2*a)*l by positivity)]
  change l * (b*N^(2*a)) < b^2 - (1-2*a)^2 * ahV n a * (N^2 / (1-a)^2)
  linarith only [h1,h4]

#print axioms atlLead
end Pairing.Work.Growth
