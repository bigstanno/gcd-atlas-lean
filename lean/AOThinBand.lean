import AOThinRows
noncomputable section
namespace Pairing.Work.Growth
open Finset
set_option maxHeartbeats 2100000
variable {n d r m : ℕ} {a u v w z : ℝ}

/-- Keep the strict square of the estimated row when proving the sign. -/
theorem aoThinPositive {w b : ℝ} (hn : 4 ≤ n) (hd : 1 ≤ d) (ap : 0 < a) (au : 2*a < 1)
    (wp : 0 ≤ w) (gap : (n:ℝ)^2 * (1-2*a)^2 ≤ ahPop n * (1-a)^4 * (1-(1-w^2)))
    (row : ∀ j : ℕ, b ≤ (d:ℝ)*(1-2*a) *
      (∑ i ∈ range (n-1), if i=j then (0:ℝ) else aoThin n d a i))
    (win : w*((n:ℝ)*ahB n a) < b) : 0 < anGain n ((n-1)/d) 1 d a := by
  have dp : (0:ℝ) < d := by exact_mod_cast hd
  have ua : 0 < 1-a := by linarith
  have cp : 0 < (d:ℝ)*(1-2*a) := mul_pos dp (sub_pos.mpr au)
  have x : (d:ℝ)^2 * ahQ n (ahX n d a) ≤ (n:ℝ)^2 / (1-a)^2 := by
    rw [le_div_iff₀ (by positivity)]
    linarith only [ahXHi hn hd ap au]
  have m := amLead hn ap au gap
  have v := mul_le_mul_of_nonneg_left x (mul_nonneg (sq_nonneg (1-2*a)) (ahVPos hn a))
  have yp := anSquared (aoThinNonneg n d a) cp.le row
  have bp := ahBOne hn ap
  have strict := pow_lt_pow_left₀ (win.trans_le (le_max_left b 0))
    (by positivity : 0 ≤ w*((n:ℝ)*ahB n a)) (show (2:ℕ) ≠ 0 by decide)
  have gt : ahV n a * ahQ n (ahX n d a) < ahQ n (aoThin n d a) := by
    apply lt_of_mul_lt_mul_left _ (sq_nonneg ((d:ℝ)*(1-2*a)))
    unfold amMass ahLead at m
    linarith only [strict,yp,m,v]
  apply pos_of_mul_pos_right _ (show 0 ≤ anScale n d a by unfold anScale; positivity)
  rw [aoThinGain hd]
  exact sub_pos.mpr gt

/-- The lower bound L on n/d, aggregate Jordan rate R and
incoming normalization B can all be adjusted independently. -/
theorem aoThinBand {L : ℕ} {R B : ℝ} (hd : 1 ≤ d) (size : 3000 ≤ n) (lp : 1 ≤ L) (large : L*d ≤ n)
    (rates : (∑ e ∈ n.divisors, anRate e a) ≤ R)
    (bp : 0 ≤ B) (base : B ≤ ahB n a)
    (up : 0 < u) (lo : u ≤ a) (ru : v ≤ 1) (wp : 0 ≤ w) (wu : w ≤ 1)
    (slope : 1-2*u ≤ v*(1-u)^2) (gap : v^2 ≤ (999/1000)*w^2)
    (mp : 0 < m) (rr : 0 < r) (ht : (m:ℝ)/r ≤ 1-2*a)
    (zp : 0 < z) (zk : z^r ≤ (L:ℝ)^m)
    (win : R+(1-2*u) < (1-w)*B*z) :
    0 < anGain n ((n-1)/d) 1 d a := by
  have hn : 4 ≤ n := by omega
  have ap := up.trans_le lo
  have au : 2*a < 1 := by linarith only [ht,show 0 < (m:ℝ)/r by positivity]
  have dp : (0:ℝ) < d := by exact_mod_cast hd
  have np : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have big : (L:ℝ) ≤ (n:ℝ)/d := by
    rw [le_div_iff₀ dp]
    exact_mod_cast large
  have one : (1:ℝ) ≤ L := by exact_mod_cast lp
  have power := amRoot (one.trans big) zp.le m r rr
    (zk.trans (pow_le_pow_left₀ (Nat.cast_nonneg L) big m)) ht
  have fac : (n:ℝ)^(2*a)*(d:ℝ)^(1-2*a)*((n:ℝ)/d)^(1-2*a) = n := by
    rw [mul_assoc,← Real.mul_rpow dp.le (by positivity),mul_div_cancel₀ _ dp.ne',
        ← Real.rpow_add np,show 2*a+(1-2*a)=1 by ring,Real.rpow_one]
  have out : anFee n d a < (1-w)*B*(n:ℝ) := by
    have h : ((∑ e ∈ n.divisors, anRate e a)+(1-2*a)) < (1-w)*B*((n:ℝ)/d)^(1-2*a) :=
      lt_of_lt_of_le (by linarith only [win,lo,rates])
        (mul_le_mul_of_nonneg_left power (mul_nonneg (sub_nonneg.mpr wu) bp))
    unfold anFee
    rw [mul_assoc]
    refine (mul_lt_mul_of_pos_right h (by positivity : 0 < (n:ℝ)^(2*a)*(d:ℝ)^(1-2*a))).trans_eq ?_
    rw [mul_assoc ((1-w)*B),mul_comm (((n:ℝ)/d)^(1-2*a)),fac]
  have short := out.trans_le (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left base (sub_nonneg.mpr wu)) np.le)
  refine aoThinPositive (w:=w) hn hd ap au wp
    (amGap size au up.le lo ru (by linarith [sq_nonneg w]) slope
      (by linarith only [gap])) (aoThinRowsOf hn hd ap au) ?_
  linarith only [short]

#print axioms aoThinBand
end Pairing.Work.Growth
