import AOEarlyWins

noncomputable section
namespace Pairing.Work.Growth
set_option maxHeartbeats 2800000

theorem apEarlyLogTen : Real.log 10 ≤ 7/3 := by
  have h := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 5/4)
  rw [show (10:ℝ) = 5/4 * 2^3 by norm_num,
      Real.log_mul (by norm_num) (by norm_num), Real.log_pow]
  push_cast
  linarith only [h, Real.log_two_lt_d9]

/-- Tangency of log at x^(1/r)=10^k gives a uniform error bound once
M^r ≤ 10^9. Each exponent interval uses a separate integer certificate. -/
private theorem apEarlyError {x a e : ℝ} (hx : 10^9 ≤ x) (r k : ℕ) (M : ℝ)
    (hr : 0 < r) (hp : 0 ≤ M) (hm : M^r ≤ 10^9)
    (ep : 0 ≤ e) (q : 0 ≤ e - 64*(r:ℝ)/10^k)
    (b : 64*(1 + (r:ℝ)*k*(7/3) - r) ≤ (e - 64*(r:ℝ)/10^k)*M)
    (ha : 2*a + 1/(r:ℝ) ≤ 1) :
    64*x^(2*a)*(1+Real.log x)/x ≤ e := by
  have xp : 0 < x := by linarith
  have rp : (0:ℝ) < r := by positivity
  have m : M ≤ x^(1/(r:ℝ)) := by
    apply (pow_le_pow_iff_left₀ hp (by positivity : 0 ≤ x^(1/(r:ℝ))) hr.ne').mp
    rw [← Real.rpow_mul_natCast xp.le,div_mul_cancel₀ _ rp.ne',Real.rpow_one]
    exact hm.trans hx
  have h := Real.log_le_sub_one_of_pos (by positivity : 0 < x^(1/(r:ℝ))/10^k)
  rw [Real.log_div (by positivity) (by positivity),Real.log_rpow xp,Real.log_pow] at h
  have hh := mul_le_mul_of_nonneg_left h rp.le
  rw [mul_sub,← mul_assoc,mul_one_div_cancel rp.ne',one_mul] at hh
  have logBound : 64*(1+Real.log x) ≤ e*x^(1/(r:ℝ)) := by
    have l := mul_le_mul_of_nonneg_left apEarlyLogTen (show 0 ≤ (r:ℝ)*k by positivity)
    have u := b.trans (mul_le_mul_of_nonneg_left m q)
    simp only [div_eq_mul_inv] at hh u l ⊢
    linarith only [l,u,hh]
  have t : x^(2*a)*x^(1/(r:ℝ)) ≤ x := by
    rw [← Real.rpow_add xp]
    exact (Real.rpow_le_rpow_of_exponent_le (show 1 ≤ x by linarith) ha).trans_eq
      (Real.rpow_one x)
  rw [div_le_iff₀ xp]
  linarith only [mul_le_mul_of_nonneg_left t ep,
    mul_le_mul_of_nonneg_left logBound (by positivity : 0 ≤ x^(2*a))]

private theorem apEarlySmall {a b e : ℝ} (hb : 0 ≤ b) (lo : b ≤ a)
    (hi : a ≤ 1/4) (he : e+1/10^8 ≤ b^2) :
    (1-2*a)^2 ≤ (1-e-1/10^8)*(1-a)^4 := by
  have h1 := pow_le_pow_left₀ hb lo 2
  have h2 := mul_le_mul_of_nonneg_left
    (show 1 ≤ 2-4*a+a^2 by linarith [sq_nonneg a]) (sq_nonneg a)
  have h3 := pow_le_pow_left₀ (show 0 ≤ 1-a by linarith)
    (show 1-a ≤ 1 by linarith) 4
  have h4 := mul_le_mul_of_nonneg_right he (show 0 ≤ (1-a)^4 by positivity)
  have h5 := mul_le_mul_of_nonneg_left h3 (show 0 ≤ b^2 by positivity)
  linarith only [h1,h2,h4,h5]

private theorem apEarlyLift {x a e l : ℝ} (hx : 10^9 ≤ x) (hi : a ≤ 1/4) (ep : 0 ≤ e)
    (bound : 64*x^(2*a)*l/x ≤ e)
    (gap : (1-2*a)^2 ≤ (1-e-1/10^8)*(1-a)^4) :
    x^2 * (1-2*a)^2 < (x-1)*(x-2)*(1-a)^4 * (1-64*x^(2*a)*l/x) := by
  have xp : 0 < x := by linarith
  have ap : 0 < 1-a := by linarith
  have h : x^2*(1-e-1/10^8) < (x-1)*(x-2)*(1-e) := by
    have v := mul_pos xp (show 0 < x-3*10^8 by linarith)
    have t := mul_nonneg (show 0 ≤ 3*x-2 by linarith) ep
    linarith only [v,t]
  have t : 0 ≤ (x-1)*(x-2)*(1-a)^4 :=
    mul_nonneg (mul_nonneg (by linarith) (by linarith)) (by positivity)
  refine (mul_le_mul_of_nonneg_left gap (sq_nonneg x)).trans_lt ?_
  refine lt_of_lt_of_le ?_ (mul_le_mul_of_nonneg_left
    (sub_le_sub (le_refl 1) bound) t)
  linarith only [mul_lt_mul_of_pos_right h (pow_pos ap 4)]

/-- A single quarter-exponent bound, scaled down by a certified
128th-power comparison on each of the earlier intervals. -/
private theorem apEarlyScale {x a c e : ℝ} (hx : 10^9 ≤ x) (j : ℕ)
    (cp : 0 < c) (hm : c^128 ≤ ((10:ℝ)^9)^j)
    (ha : (j:ℝ)/128 + 2*a ≤ 1/2) (ce : c*e = 1/20) :
    64*x^(2*a)*(1+Real.log x)/x ≤ e := by
  have xp : 0 < x := by linarith
  have x1 : 1 ≤ x := by linarith
  have t : 64*x^(2*(1/4:ℝ))*(1+Real.log x)/x ≤ 1/20 :=
    apEarlyError hx 2 4 31600 (by decide) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have m : c ≤ x^((j:ℝ)/128) := by
    apply (pow_le_pow_iff_left₀ cp.le (by positivity : 0 ≤ x^((j:ℝ)/128))
      (by decide : (128:ℕ) ≠ 0)).mp
    rw [← Real.rpow_mul_natCast xp.le, show (j:ℝ)/128 * (↑(128:ℕ):ℝ) = j by
      push_cast; ring,Real.rpow_natCast]
    exact hm.trans (pow_le_pow_left₀ (by positivity) hx j)
  have u : c*x^(2*a) ≤ x^(2*(1/4:ℝ)) := by
    refine (mul_le_mul_of_nonneg_right m (by positivity)).trans ?_
    rw [← Real.rpow_add xp]
    exact Real.rpow_le_rpow_of_exponent_le x1 (by linarith)
  have l : 0 ≤ 1+Real.log x := by linarith [Real.log_nonneg x1]
  apply le_of_mul_le_mul_left _ cp
  rw [ce,← mul_div_assoc,div_le_iff₀ xp]
  rw [div_le_iff₀ xp] at t
  linarith only [t,mul_le_mul_of_nonneg_right u l]

/-- The small exponent condition holds already at n ≥ 10^9. -/
theorem apEarly {n : ℕ} (hn : 10^9 ≤ n) {a : ℝ} (lo : 1/512 ≤ a) (hi : a ≤ 1/4) :
    ahCondition n a := by
  have h : (10:ℝ)^9 ≤ n := by exact_mod_cast hn
  unfold ahCondition ahPop
  rcases le_total a (1/128) with t|l1
  · refine apEarlyLift h hi (by norm_num : (0:ℝ) ≤ 1/(20*20000))
      (apEarlyScale h 62 (by norm_num : (0:ℝ) < 20000) (by norm_num) ?_ (by norm_num))
      (apEarlySmall (by norm_num) lo hi (by norm_num))
    push_cast
    linarith
  rcases le_total a (1/32) with t|l2
  · refine apEarlyLift h hi (by norm_num : (0:ℝ) ≤ 1/(20*8000))
      (apEarlyScale h 56 (by norm_num : (0:ℝ) < 8000) (by norm_num) ?_ (by norm_num))
      (apEarlySmall (by norm_num) l1 hi (by norm_num))
    push_cast
    linarith
  rcases le_total a (1/8) with t|l3
  · refine apEarlyLift h hi (by norm_num : (0:ℝ) ≤ 1/(20*150))
      (apEarlyScale h 32 (by norm_num : (0:ℝ) < 150) (by norm_num) ?_ (by norm_num))
      (apEarlySmall (by norm_num) l2 hi (by norm_num))
    push_cast
    linarith
  rcases le_total a (1/5) with t|l4
  · refine apEarlyLift h hi (by norm_num : (0:ℝ) ≤ 1/(20*6))
      (apEarlyScale h 12 (by norm_num : (0:ℝ) < 6) (by norm_num) ?_ (by norm_num))
      (apEarlySmall (by norm_num) l3 hi (by norm_num))
    push_cast
    linarith
  rcases le_total a (9/40) with t|l5
  · refine apEarlyLift h hi (by norm_num : (0:ℝ) ≤ 1/(20*2))
      (apEarlyScale h 6 (by norm_num : (0:ℝ) < 2) (by norm_num) ?_ (by norm_num))
      (apEarlySmall (by norm_num) l4 hi (by norm_num))
    push_cast
    linarith
  · refine apEarlyLift h hi (by norm_num : (0:ℝ) ≤ 1/(20*1))
      (apEarlyScale h 0 (by norm_num : (0:ℝ) < 1) (by norm_num) ?_ (by norm_num))
      (apEarlySmall (by norm_num) l5 hi (by norm_num))
    push_cast
    linarith

#print axioms apEarly

variable {n : ℕ} {a : ℝ}

theorem apSmallPower (hn : 4 ≤ n) (up : n ≤ 10^10) (hi : a ≤ 1/512) :
    (n:ℝ)^(2*a) ≤ 11/10 := by
  have np : (1:ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  refine (Real.rpow_le_rpow_of_exponent_le np (show 2*a ≤ 1/256 by linarith)).trans ?_
  apply (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by decide : (256:ℕ) ≠ 0)).mp
  rw [← Real.rpow_mul_natCast (by positivity : (0:ℝ) ≤ n),
    show (1:ℝ)/256 * (↑(256:ℕ):ℝ) = 1 by norm_num,Real.rpow_one]
  exact le_trans (show (n:ℝ) ≤ 10^10 by exact_mod_cast up) (by norm_num)

/-- For the narrow strip a sixfold error margin suffices. -/
theorem apMargin (size : 10^9 ≤ n) (lo : 1/2048 ≤ a) (hi : a ≤ 1/512)
    (power : (n:ℝ)^(2*a) ≤ 11/10) :
    6 * ahErr n a < ahLead n a := by
  have hn : 4 ≤ n := by omega
  have ha : 0 < a := by linarith
  have au : 2*a < 1 := by linarith
  have sz : (10:ℝ)^9 ≤ n := by exact_mod_cast size
  have error : 64*(n:ℝ)^(2*a)*3/n ≤ 212/10^9 := by
    rw [div_le_iff₀ (by linarith : (0:ℝ) < n)]
    linarith only [sz,power]
  have h := apEarlyLift sz (show a ≤ 1/4 by linarith)
    (by norm_num : (0:ℝ) ≤ 212/10^9) error
    (apEarlySmall (by norm_num) lo (by linarith) (by norm_num))
  let N := (n:ℝ)
  let b := N * ahB n a
  let l : ℝ := 3
  have np : 0 < N := Nat.cast_pos.mpr (by omega)
  have bn : N ≤ b := le_mul_of_one_le_right np.le (ahBOne hn ha)
  have bp := np.trans_le bn
  have lp : 0 ≤ l := by norm_num [l]
  have ua : 0 < 1-a := by linarith
  have mp := ahPopPos hn
  have v : ahV n a * ahPop n * (1-a)^2 ≤ b^2 := by
    rw [ahV,div_mul_cancel₀ _ mp.ne',mul_comm]
    exact ahVHi hn ha au
  have h1 : (1-2*a)^2 * ahV n a * (N^2 / (1-a)^2) <
      b^2 * (1 - 64*N^(2*a)*l/N) := by
    apply lt_of_mul_lt_mul_right _ (show 0 ≤ ahPop n * (1-a)^4 by positivity)
    have h2 := mul_le_mul_of_nonneg_right v (show 0 ≤ N^2 * (1-2*a)^2 by positivity)
    have h3 : N^2 * (1-2*a)^2 < ahPop n * (1-a)^4 * (1-64*N^(2*a)*l/N) := h
    calc
      _ = ahV n a * ahPop n * (1-a)^2 * (N^2 * (1-2*a)^2) := by field_simp
      _ ≤ _ := h2
      _ < _ := by linarith only [mul_lt_mul_of_pos_left h3 (pow_pos bp 2)]
  have h4 : 2 * (32*b*N^(2*a)*l) ≤ b^2 * (64*N^(2*a)*l/N) := by
    rw [← mul_div_assoc,le_div_iff₀ np]
    linarith only [mul_le_mul_of_nonneg_right bn
      (show 0 ≤ 64*b*N^(2*a)*l by positivity)]
  change 6 * (32*b*N^(2*a)) < b^2 - (1-2*a)^2 * ahV n a * (N^2 / (1-a)^2)
  unfold l at h1 h4
  linarith only [h1,h4]

#print axioms apMargin
end Pairing.Work.Growth
