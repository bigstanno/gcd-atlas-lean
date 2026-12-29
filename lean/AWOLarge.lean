import ATNNull
noncomputable section
namespace Pairing.Work.Growth
set_option maxHeartbeats 2100000

/-- On the first interval, bound the cubic remainder about the left endpoint.
On the second, use the nonnegative chord factors. -/
private theorem awoSmallPoly {u : ℝ} (lo : 216/100 ≤ u) (hi : u ≤ 11/2) :
    let e := 4*(84/100*u-1)
    let l := 4*(u-1)+405/1000*e+4/5
    (109/5)*u^3 ≤ (515/100)*(l*(l-1)+68/100*e*(e-1)) := by
  intro e l
  unfold l e
  rcases le_total u 3 with h|h
  · have c := mul_nonneg (sub_nonneg.mpr h) (sq_nonneg (u-216/100))
    linarith only [c, sq_nonneg (u-216/100),lo]
  · have t := mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr hi)
    linarith only [mul_nonneg (sub_nonneg.mpr h) t,t,h,hi]

private theorem awoMidPoly {u : ℝ} (lo : 11/2 ≤ u) (hi : u ≤ 313/50) :
    let e := 4*(84/100*u-1)
    let l := 4*(u-1)+405/1000*e+4/5
    (109/5)*u^3 ≤ (11/2)*(l*(l-1)+68/100*e*(e-1)) := by
  intro e l
  unfold l e
  have t := mul_nonneg (sub_nonneg.mpr lo) (sub_nonneg.mpr hi)
  linarith only [mul_nonneg (sub_nonneg.mpr lo) t,t,lo,hi]

private theorem awoLargePoly {u : ℝ} (lo : 313/50 ≤ u) :
    let e := 4*(84/100*u-1)
    let l := 4*(u-1)+405/1000*e+4/5
    17*u^2 ≤ (7/10)*(l*(l-1)+68/100*e*(e-1)) := by
  intro e l
  unfold l e
  linarith only [sq_nonneg (u-313/50),lo]

/-- The smaller-prime coefficient for all primes p ≥ 11. The high-u branch
uses y² ≤ 2x and the low-u branch uses y² ≤ x. -/
theorem awoLarge {p : ℕ} {x a : ℝ} (pg : 11 ≤ p) (big : 500000 ≤ x)
    (far : 1582 * (↑(2*p:ℕ):ℝ) ≤ x)
    (sq : (↑(2*p:ℕ):ℝ)^2 ≤ 2*x) (lo : 3/8 ≤ a) (hi : a ≤ 1/2) :
    let y := (↑(2*p:ℕ):ℝ)
    let u := y^(1/4:ℝ)
    let e := 4*(84/100*u-1)
    let l := 4*(u-1)+405/1000*e+4/5
    atnFactor p*x^(1-3*a) ≤ (y^2)^(1-3*a)*((l*(l-1)+68/100*e*(e-1))/u^2) := by
  intro y u e l
  have yp : 0 < y := by unfold y; exact_mod_cast (show 0 < 2*p by omega)
  have xp : 0 < x := by linarith
  have up : 0 < u := by unfold u; positivity
  have eq : u^4 = y := by
    unfold u
    rw [← Real.rpow_mul_natCast yp.le,show (1/4:ℝ)*(↑(4:ℕ):ℝ)=1 by norm_num,Real.rpow_one]
  have ul : 216/100 ≤ u := by
    apply (pow_le_pow_iff_left₀ (by norm_num : (0:ℝ) ≤ 216/100) up.le (by decide : (4:ℕ) ≠ 0)).mp
    rw [eq]
    have yt : 22 ≤ y := by unfold y; exact_mod_cast (show 22 ≤ 2*p by omega)
    linarith
  let t := 1-3*a
  have t0 : t ≤ -(1/8:ℝ) := by unfold t; linarith
  have tl : -(1/2:ℝ) ≤ t := by unfold t; linarith
  have sp : 0 < y^2 := by positivity
  let budget := (l*(l-1)+68/100*e*(e-1))/u^2
  change atnFactor p*x^t ≤ (y^2)^t * budget
  rcases le_total (313/50) u with hu|hu
  · have large : 768 ≤ p := by
      have b := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 313/50) hu 4
      rw [eq] at b
      by_contra! h
      have small : y ≤ 1534 := by unfold y; exact_mod_cast (show 2*p ≤ 1534 by omega)
      linarith only [small,b]
    rw [atnFactor,ite_eq_left large]
    have cmp : (7/10)*x^t ≤ (y^2)^t := by
      have s : y^2 ≤ (10/7)^2*x := by linarith only [sq,xp]
      refine le_trans ?_ (Real.rpow_le_rpow_of_nonpos sp s (by linarith))
      rw [Real.mul_rpow (by norm_num : (0:ℝ) ≤ (10/7)^2) xp.le]
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      refine le_trans ?_ (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ (10/7)^2) tl)
      rw [Real.rpow_neg (by norm_num : (0:ℝ) ≤ (10/7)^2),← Real.sqrt_eq_rpow,
        Real.sqrt_sq (by norm_num : (0:ℝ) ≤ 10/7)]
      norm_num
    have b : 170/7 ≤ budget := by
      unfold budget
      rw [le_div_iff₀ (by positivity : 0 < u^2)]
      linarith only [show 17*u^2 ≤ (7/10)*(l*(l-1)+68/100*e*(e-1)) from awoLargePoly hu]
    linarith only [mul_le_mul_of_nonneg_left b (show 0 ≤ (y^2)^t by positivity),cmp]
  · have sm : y^2 ≤ x := by
      have yt : y ≤ (313/50)^4 := by rw [← eq]; exact pow_le_pow_left₀ up.le hu 4
      exact le_trans (by rw [pow_two]; exact mul_le_mul_of_nonneg_right (by linarith only [yt]) yp.le) far
    have cmp := Real.rpow_le_rpow_of_exponent_le ((one_le_div sp).mpr sm) t0
    rw [Real.div_rpow xp.le sp.le, Real.rpow_neg (div_pos xp sp).le,Real.div_rpow xp.le sp.le,
        show (y^2)^(1/8:ℝ)=u by
          unfold u
          rw [← Real.rpow_natCast_mul yp.le,show (↑(2:ℕ):ℝ)*(1/8:ℝ)=1/4 by norm_num]] at cmp
    have poly : (109/5)*u^3 ≤ x^(1/8:ℝ)*(l*(l-1)+68/100*e*(e-1)) := by
      have pos : 0 ≤ l*(l-1)+68/100*e*(e-1) := by
        have ep : 1 ≤ e := by unfold e; linarith only [ul]
        have lp : 1 ≤ l := by unfold l; linarith only [ul,ep]
        exact add_nonneg (mul_nonneg (by linarith) (by linarith))
          (mul_nonneg (by linarith) (by linarith))
      have root (z : ℝ) (hz : 0 ≤ z) (h : z^8 ≤ x) : z ≤ x^(1/8:ℝ) := by
        apply (pow_le_pow_iff_left₀ hz
          (by positivity : 0 ≤ x^(1/8:ℝ)) (by decide : (8:ℕ) ≠ 0)).mp
        rw [← Real.rpow_mul_natCast xp.le,show (1/8:ℝ)*(↑(8:ℕ):ℝ)=1 by norm_num,Real.rpow_one]
        exact h
      rcases le_total u (11/2) with h|h
      · exact (awoSmallPoly ul h).trans (mul_le_mul_of_nonneg_right
          (root _ (by norm_num) (by linarith only [big])) pos)
      · have yt : (11/2)^4 ≤ y := by rw [← eq]; exact pow_le_pow_left₀ (by norm_num) h 4
        change 1582*y ≤ x at far
        exact (awoMidPoly h hu).trans (mul_le_mul_of_nonneg_right
          (root _ (by norm_num) (by linarith only [yt,far])) pos)
    have b : (109/5)*(u/x^(1/8:ℝ)) ≤ budget := by
      unfold budget
      rw [le_div_iff₀ (by positivity : 0 < u^2),← mul_div_assoc, div_mul_eq_mul_div,
        div_le_iff₀ (by positivity : 0 < x^(1/8:ℝ))]
      linarith only [poly]
    rw [inv_div] at cmp
    have cb := (div_le_iff₀ (by positivity : 0 < (y^2)^t)).mp cmp
    have fac : atnFactor p ≤ 109/5 := by unfold atnFactor; split <;> norm_num
    refine (mul_le_mul_of_nonneg_right fac (show 0 ≤ x^t by positivity)).trans ?_
    linarith only [cb,mul_le_mul_of_nonneg_left b (show 0 ≤ (y^2)^t by positivity)]

#print axioms awoLarge
end Pairing.Work.Growth
