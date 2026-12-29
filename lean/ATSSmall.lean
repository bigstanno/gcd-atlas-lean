import ATSEndpoints
noncomputable section
namespace Pairing.Work.Growth
set_option maxHeartbeats 2500000

/-- Three small-prime endpoint certificates suffice on the whole band,
since x^t/(y^2)^t decreases in a when x ≥ y^2. -/
theorem atsSmall {p : ℕ} {x a : ℝ} (hp : p.Prime) (pg : 3 ≤ p) (sm : p < 11)
    (big : 5000000 ≤ x) (lo : 3/8 ≤ a) (_hi : a ≤ 1/2) :
    let y := (↑(2*p:ℕ):ℝ)
    let u := y^(1/4:ℝ)
    atnFactor p*x^(1-3*a) ≤ (y^2)^(1-3*a)*
      ((ahQ (2*p) (atrF (2*p))+68/100*ahQ (2*p) (atrE (2*p)))/u^2) := by
  intro y u
  have yp : 0 < y := by unfold y; exact_mod_cast (show 0 < 2*p by omega)
  have xp : 0 < x := by linarith
  have up : 0 < u := by unfold u; positivity
  let t := 1-3*a
  have t0 : t ≤ -(1/8:ℝ) := by unfold t; linarith
  have sp : 0 < y^2 := by positivity
  let budget := (ahQ (2*p) (atrF (2*p))+68/100*ahQ (2*p) (atrE (2*p)))/u^2
  change atnFactor p*x^t ≤ (y^2)^t * budget
  have bound : y^2 ≤ x := by
    have yt : y ≤ 20 := by unfold y; exact_mod_cast (show 2*p ≤ 20 by omega)
    linarith only [pow_le_pow_left₀ yp.le yt 2,big]
  have cmp := Real.rpow_le_rpow_of_exponent_le ((one_le_div sp).mpr bound) t0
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
    linarith only [show (109/5)*u^3 ≤ (687/100)*(ahQ (2*p) (atrF (2*p))+68/100*ahQ (2*p) (atrE (2*p))) from atsEndpoints hp pg sm]
  rw [inv_div] at cmp
  have cb : x^t / (y^2)^t ≤ u/(687/100) := cmp.trans (div_le_div_of_nonneg_left up.le (by norm_num) z)
  rw [div_le_iff₀ (by positivity)] at cb
  have fac : atnFactor p ≤ 109/5 := by unfold atnFactor; split <;> norm_num
  refine (mul_le_mul_of_nonneg_right fac (show 0 ≤ x^t by positivity)).trans ?_
  linarith only [cb,mul_le_mul_of_nonneg_left b (show 0 ≤ (y^2)^t by positivity)]

#print axioms atsSmall
end Pairing.Work.Growth
