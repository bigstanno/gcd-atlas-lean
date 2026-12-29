import ASDMix
noncomputable section
namespace Pairing.Work.Growth
open Finset
set_option maxHeartbeats 2200000
variable {p q d n : ℕ} {a : ℝ}

def asdWeight (a : ℝ) : ℝ := (1000501/1000000)*((1-2*a)/(1-a)^2)

private theorem asdGap (size : 3000 ≤ n) (ap : 0 < a) (au : 2*a < 1) :
    (n:ℝ)^2 * (1-2*a)^2 ≤ ahPop n * (1-a)^4 * (1-(1-asdWeight a^2)) := by
  let v := (1-2*a)/(1-a)^2
  have ua : 0 < 1-a := by linarith
  have vu : v ≤ 1 := by
    unfold v
    rw [div_le_one (by positivity)]
    nlinarith [sq_nonneg a]
  refine amGap size au ap.le le_rfl vu (by linarith only [sq_nonneg (asdWeight a)]) ?_ ?_
  · unfold v
    rw [div_mul_cancel₀ _ (by positivity)]
  · change v^2 ≤ (999/1000)*(1-(1-((1000501/1000000)*v)^2))
    linarith only [sq_nonneg v]

/-- A dimensionless gain test. B only needs to bound the first pair of
Jordan components from below, and R bounds every even rate. -/
theorem asdGain {B R z : ℝ} (hp : p.Prime) (hq : q.Prime) (pg : 3 ≤ p) (le : p ≤ q)
    (hd : 1 ≤ d) (size : 3000 ≤ 2*(p*q)) (ap : 0 < a) (au : 2*a < 1)
    (wu : asdWeight a ≤ 1) (rt : (1-R)*(2:ℝ)^(2*a) ≤ 1)
    (bp : 0 ≤ B) (base : B ≤ ahB 2 a)
    (power : z ≤ (((2*(p*q):ℕ):ℝ)/d)^(1-2*a))
    (win : (1+3*asdWeight a)*(1+R)+(1-2*a) < (1-asdWeight a)*B*z) :
    0 < anGain (2*(p*q)) ((2*(p*q)-1)/d) 1 d a := by
  let n := 2*(p*q)
  have hn : 4 ≤ n := by unfold n; omega
  have dp : (0:ℝ) < d := by exact_mod_cast hd
  have np : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have sp := sub_nonneg.mpr wu
  have tp := sub_pos.mpr au
  have wp : 0 ≤ asdWeight a := by unfold asdWeight; positivity
  have fac : (n:ℝ)^(2*a)*(d:ℝ)^(1-2*a)*((n:ℝ)/d)^(1-2*a) = n := by
    rw [mul_assoc,← Real.mul_rpow dp.le (by positivity),mul_div_cancel₀ _ dp.ne',
        ← Real.rpow_add np,show 2*a+(1-2*a)=1 by ring,Real.rpow_one]
  have short : ((1+3*asdWeight a)*(1+R)+(1-2*a))*((n:ℝ)^(2*a)*(d:ℝ)^(1-2*a)) <
      (1-asdWeight a)*ahB 2 a*(n:ℝ) := by
    have h : (1+3*asdWeight a)*(1+R)+(1-2*a) < (1-asdWeight a)*B*((n:ℝ)/d)^(1-2*a) :=
      win.trans_le (mul_le_mul_of_nonneg_left power (mul_nonneg sp bp))
    refine lt_of_lt_of_le ?_ (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left base sp) np.le)
    refine (mul_lt_mul_of_pos_right h (by positivity : 0 < (n:ℝ)^(2*a)*(d:ℝ)^(1-2*a))).trans_eq ?_
    rw [mul_assoc ((1-asdWeight a)*B),mul_comm (((n:ℝ)/d)^(1-2*a)),fac]
  refine aoThinPositive hn hd ap au wp (asdGap size ap au)
    (asdMix hn hd (dvd_mul_right 2 (p*q)) ap au wp wu (asdRateSum hp hq pg le ap rt)
      (asdRatePair ap rt)) ?_
  linarith only [short]

#print axioms asdGain
end Pairing.Work.Growth
