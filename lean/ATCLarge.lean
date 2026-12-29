import ATNNull
noncomputable section
namespace Pairing.Work.Growth
set_option maxHeartbeats 2100000

/-- On the first interval, bound the cubic remainder about the left endpoint.
On the second, use the nonnegative chord factors. -/
private theorem atcSmallPoly {u : ℝ} (lo : 216/100 ≤ u) (hi : u ≤ 13/2) :
    let e := 4*(84/100*u-1)
    let l := 4*(u-1)+405/1000*e
    (109/5)*u^3 ≤ (687/100)*(l*(l-1)+68/100*e*(e-1)) := by
  intro e l
  unfold l e
  rcases le_total u 3 with h|h
  · have c := mul_nonneg (sub_nonneg.mpr h) (sq_nonneg (u-216/100))
    linarith only [c, sq_nonneg (u-216/100),lo]
  · have t := mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr hi)
    linarith only [mul_nonneg (sub_nonneg.mpr h) t,t,h,hi]

private theorem atcLargePoly {u : ℝ} (lo : 13/2 ≤ u) :
    let e := 4*(84/100*u-1)
    let l := 4*(u-1)+405/1000*e
    17*u^2 ≤ (7/10)*(l*(l-1)+68/100*e*(e-1)) := by
  intro e l
  unfold l e
  linarith only [sq_nonneg (u-13/2),lo]

/-- The smaller-prime coefficient for all primes p ≥ 11. The high-u branch
uses y² ≤ 2x and the low-u branch uses y² ≤ x. -/
theorem atcLarge {p : ℕ} {x a : ℝ} (pg : 11 ≤ p) (big : 5000000 ≤ x)
    (sq : (↑(2*p:ℕ):ℝ)^2 ≤ 2*x) (lo : 3/8 ≤ a) (hi : a ≤ 1/2) :
    let y := (↑(2*p:ℕ):ℝ)
    let u := y^(1/4:ℝ)
    let e := 4*(84/100*u-1)
    let l := 4*(u-1)+405/1000*e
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
  rcases le_total (13/2) u with hu|hu
  · have large : 768 ≤ p := by
      have b := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 13/2) hu 4
      rw [eq] at b
      by_contra! h
      have small : y ≤ 1536 := by unfold y; exact_mod_cast (show 2*p ≤ 1536 by omega)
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
      linarith only [show 17*u^2 ≤ (7/10)*(l*(l-1)+68/100*e*(e-1)) from atcLargePoly hu]
    linarith only [mul_le_mul_of_nonneg_left b (show 0 ≤ (y^2)^t by positivity),cmp]
  · have sm : y^2 ≤ x := by
      have yt : y ≤ (13/2)^4 := by rw [← eq]; exact pow_le_pow_left₀ up.le hu 4
      linarith only [pow_le_pow_left₀ yp.le yt 2,big]
    have cmp := Real.rpow_le_rpow_of_exponent_le ((one_le_div sp).mpr sm) t0
    rw [Real.div_rpow xp.le sp.le, Real.rpow_neg (div_pos xp sp).le,Real.div_rpow xp.le sp.le,
        show (y^2)^(1/8:ℝ)=u by
          unfold u
          rw [← Real.rpow_natCast_mul yp.le,show (↑(2:ℕ):ℝ)*(1/8:ℝ)=1/4 by norm_num]] at cmp
    have z : 687/100 ≤ x^(1/8:ℝ) := by
      apply (pow_le_pow_iff_left₀ (by norm_num : (0:ℝ) ≤ 687/100)
        (by positivity : 0 ≤ x^(1/8:ℝ)) (by decide : (8:ℕ) ≠ 0)).mp
      rw [← Real.rpow_mul_natCast xp.le,show (1/8:ℝ)*(↑(8:ℕ):ℝ)=1 by norm_num,Real.rpow_one]
      linarith
    have b : (109/5)*(u/(687/100)) ≤ budget := by
      unfold budget
      rw [le_div_iff₀ (by positivity : 0 < u^2)]
      linarith only [show (109/5)*u^3 ≤ (687/100)*(l*(l-1)+68/100*e*(e-1)) from atcSmallPoly ul hu]
    rw [inv_div] at cmp
    have cb : x^t / (y^2)^t ≤ u/(687/100) := cmp.trans (div_le_div_of_nonneg_left up.le (by norm_num) z)
    rw [div_le_iff₀ (by positivity)] at cb
    have fac : atnFactor p ≤ 109/5 := by unfold atnFactor; split <;> norm_num
    refine (mul_le_mul_of_nonneg_right fac (show 0 ≤ x^t by positivity)).trans ?_
    linarith only [cb,mul_le_mul_of_nonneg_left b (show 0 ≤ (y^2)^t by positivity)]

#print axioms atcLarge
end Pairing.Work.Growth
