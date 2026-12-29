import APEarlyWins
noncomputable section
namespace Pairing.Work.Growth
set_option maxHeartbeats 2900000

/-- Keep the factor (1-b)^4 in the error when the interval starts at b. -/
theorem aqEarlyGap {a b e : ℝ} (hb : 0 ≤ b) (lo : b ≤ a) (hi : a ≤ 1/4)
    (ep : 0 ≤ e) (he : (e+1/25000000)*(1-b)^4 ≤ b^2) :
    (1-2*a)^2 ≤ (1-e-1/25000000)*(1-a)^4 := by
  have h1 := pow_le_pow_left₀ hb lo 2
  have h2 := mul_le_mul_of_nonneg_left
    (show 1 ≤ 2-4*a+a^2 by linarith [sq_nonneg a]) (sq_nonneg a)
  have h3 := pow_le_pow_left₀ (show 0 ≤ 1-a by linarith)
    (show 1-a ≤ 1-b by linarith) 4
  have h4 := mul_le_mul_of_nonneg_left h3 (show 0 ≤ e+1/25000000 by positivity)
  linarith only [h1,h2,h4,he]

theorem aqEarlyLift {x a e l : ℝ} (hx : 10^8 ≤ x) (hi : a ≤ 1/4) (ep : 0 ≤ e)
    (bound : l ≤ e)
    (gap : (1-2*a)^2 ≤ (1-e-1/25000000)*(1-a)^4) :
    x^2 * (1-2*a)^2 < (x-1)*(x-2)*(1-a)^4 * (1-l) := by
  have xp : 0 < x := by linarith
  have ap : 0 < 1-a := by linarith
  have h : x^2*(1-e-1/25000000) < (x-1)*(x-2)*(1-e) := by
    have v := mul_pos xp (show 0 < x-3*25000000 by linarith)
    have t := mul_nonneg (show 0 ≤ 3*x-2 by linarith) ep
    linarith only [v,t]
  have t : 0 ≤ (x-1)*(x-2)*(1-a)^4 :=
    mul_nonneg (mul_nonneg (by linarith) (by linarith)) (by positivity)
  refine (mul_le_mul_of_nonneg_left gap (sq_nonneg x)).trans_lt ?_
  refine lt_of_lt_of_le ?_ (mul_le_mul_of_nonneg_left
    (sub_le_sub (le_refl 1) bound) t)
  linarith only [mul_lt_mul_of_pos_right h (pow_pos ap 4)]

/-- A margin with free power and cost caps on the narrow strip. -/
theorem aqTinyMargin {n : ℕ} {a c l : ℝ} (size : 10^8 ≤ n)
    (lo : 1/2048 ≤ a) (hi : a ≤ 1/128) (nB : (n:ℝ)^(2*a) ≤ c)
    (cp : 0 ≤ c) (lp : 0 ≤ l) (margin : l*c/10^8 + 1/25000000 ≤ a^2) :
    l * (((n:ℝ)*ahB n a)*(n:ℝ)^(2*a)) < ahLead n a := by
  have hn : 4 ≤ n := by omega
  have ha : 0 < a := by linarith
  have au : 2*a < 1 := by linarith
  have sz : (10:ℝ)^8 ≤ n := by exact_mod_cast size
  have error : (n:ℝ)^(2*a)*l/n ≤ l*c/10^8 := by
    rw [mul_comm _ l]
    exact (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left nB lp)
      (by positivity : (0:ℝ) ≤ n)).trans
      (div_le_div_of_nonneg_left (by positivity) (by norm_num) sz)
  have gap : (l*c/10^8 + 1/25000000)*(1-a)^4 ≤ a^2 := by
    refine le_trans (mul_le_of_le_one_right (by positivity) ?_) margin
    exact pow_le_one₀ (by linarith) (by linarith)
  have h := aqEarlyLift sz (show a ≤ 1/4 by linarith)
    (show 0 ≤ l*c/10^8 by positivity) error
    (aqEarlyGap ha.le le_rfl (by linarith) (by positivity) gap)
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

#print axioms aqTinyMargin
end Pairing.Work.Growth
