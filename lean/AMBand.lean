import AMDom
noncomputable section
namespace Pairing.Work.Growth
open Finset
set_option maxHeartbeats 2500000
variable {a b : ℝ} {n d q : ℕ}

variable {c u v t : ℝ}

theorem amRoot {x y : ℝ} (hx : 1 ≤ x) (hy : 0 ≤ y) (m r : ℕ) (hr : 0 < r)
    (cert : y^r ≤ x^m) (ht : (m:ℝ)/r ≤ t) :
    y ≤ x^t := by
  have xp := zero_le_one.trans hx
  refine le_trans ?_ (Real.rpow_le_rpow_of_exponent_le hx ht)
  apply (pow_le_pow_iff_left₀ hy (by positivity : 0 ≤ x^((m:ℝ)/r)) hr.ne').mp
  rw [← Real.rpow_mul_natCast xp,div_mul_cancel₀ _ (by positivity : (r:ℝ) ≠ 0),Real.rpow_natCast]
  exact cert

theorem amGap (size : 3000 ≤ n) (au : 2*a < 1)
    (up : 0 ≤ u) (lo : u ≤ a) (ru : v ≤ 1) (cu : c ≤ 1)
    (slope : 1-2*u ≤ v*(1-u)^2) (margin : v^2 ≤ (999/1000)*(1-c)) :
    (n:ℝ)^2 * (1-2*a)^2 ≤ ahPop n * (1-a)^4 * (1-c) := by
  have b : 1-2*a ≤ v*(1-a)^2 := by
    have y : 0 ≤ 2 - v*(2-a-u) := by
      have r := mul_le_mul_of_nonneg_right ru (show 0 ≤ 2-a-u by linarith)
      linarith
    linarith only [slope,mul_nonneg (sub_nonneg.mpr lo) y]
  have t : (3000:ℝ) ≤ n := by exact_mod_cast size
  have pop : 999/1000 * (n:ℝ)^2 ≤ ahPop n := by
    unfold ahPop
    nlinarith [mul_nonneg (Nat.cast_nonneg n) (show 0 ≤ (n:ℝ)-3000 by linarith)]
  have x := pow_le_pow_left₀ (sub_nonneg.mpr au.le) b 2
  refine (mul_le_mul_of_nonneg_left x (sq_nonneg _)).trans ?_
  have r := mul_le_mul_of_nonneg_right margin
    (show 0 ≤ (n:ℝ)^2 * (1-a)^4 by positivity)
  have w := mul_le_mul_of_nonneg_right pop
    (mul_nonneg (show 0 ≤ (1-a)^4 by positivity) (sub_nonneg.mpr cu))
  linarith only [r,w]

theorem amBand {k m r : ℕ} {w z y : ℝ}
    (size : 10^11 ≤ n) (card : n.divisors.card ≤ 8)
    (up : 0 < u) (lo : u ≤ a) (ru : v ≤ 1) (cu : c ≤ 1)
    (slope : 1-2*u ≤ v*(1-u)^2) (margin : v^2 ≤ (999/1000)*(1-c))
    (mp : 0 < m) (rr : 0 < r) (ht : (m:ℝ)/r ≤ 1-2*a)
    (kp : 1 ≤ k) (ku : k ≤ 10^11)
    (wp : 0 < w) (zp : 0 < z) (yp : 0 < y)
    (wk : w^r ≤ (k:ℝ)^m) (zk : z^r * (k:ℝ)^m ≤ ((10:ℝ)^11)^m)
    (yk : y^r ≤ ((10:ℝ)^11)^m)
    (large : 32/z ≤ c)
    (win : 2*(1 / ((m:ℝ)/r*w))*(1-c) < c-32/y)
    {K : Finset ℕ} (ks : K ⊆ Icc 1 (n-1)) (one : 1 ∈ K) : ahDom n a K := by
  have t : (10:ℝ)^11 ≤ n := by exact_mod_cast size
  have kl : (1:ℝ) ≤ k := by exact_mod_cast kp
  have kr := zero_lt_one.trans_le kl
  have uk : (k:ℝ) ≤ n := by exact_mod_cast ku.trans size
  have pos : 0 < (m:ℝ)/r := by positivity
  have au : 2*a < 1 := by linarith only [pos,ht]
  have tx := pow_le_pow_left₀ (by positivity : (0:ℝ) ≤ 10^11) t m
  have cut : 32*(k:ℝ)^(1-2*a) ≤ c*(n:ℝ)^(1-2*a) := by
    have zc := amRoot ((one_le_div kr).mpr uk) zp.le m r rr
      (by rw [div_pow,le_div_iff₀ (by positivity)]; exact zk.trans tx) ht
    rw [Real.div_rpow (by positivity) kr.le,le_div_iff₀ (by positivity)] at zc
    have cp : 0 ≤ c := le_trans (by positivity) large
    linarith only [mul_le_mul_of_nonneg_right ((div_le_iff₀ zp).mp large)
      (show 0 ≤ (k:ℝ)^(1-2*a) by positivity),mul_le_mul_of_nonneg_left zc cp]
  have fee : 32 ≤ (32/y)*(n:ℝ)^(1-2*a) := by
    have yy := amRoot (show (1:ℝ) ≤ n by linarith) yp.le m r rr (yk.trans tx) ht
    exact (le_of_eq (div_mul_cancel₀ 32 yp.ne').symm).trans
      (mul_le_mul_of_nonneg_left yy (by positivity))
  have loss : 1 / ((1-2*a)*(k:ℝ)^(1-2*a)) ≤ 1 / ((m:ℝ)/r*w) :=
    one_div_le_one_div_of_le (mul_pos pos wp)
      (mul_le_mul ht (amRoot kl wp.le m r rr wk ht) wp.le (pos.le.trans ht))
  exact amDom (by omega) card (up.trans_le lo) au (amGap (by omega) au up.le lo ru cu slope margin)
    cu kp cut fee loss win ks one

#print axioms amBand
end Pairing.Work.Growth
