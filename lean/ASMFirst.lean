import ASDWide
import ARFirst
noncomputable section
namespace Pairing.Work.Growth
open Finset Board
set_option maxHeartbeats 2100000
variable {n : ℕ} {a b c h : ℝ} {k : ℕ}

/-- The first contribution depends on an adjustable fraction b of the
incoming mass. The two mandatory divisors pay its entire endpoint cost. -/
theorem asmFirst {p q : ℕ} {B R z : ℝ} (hp : p.Prime) (hq : q.Prime) (pg : 3 ≤ p)
    (le : p ≤ q) (size : 10^7 ≤ 2*(p*q)) (ap : 0 < a) (au : 2*a < 1)
    (bp : 0 ≤ b) (bu : b ≤ 1) (rt : (1-R)*(2:ℝ)^(2*a) ≤ 1)
    (pp : 0 ≤ B) (base : B ≤ ahB 2 a)
    (power : z ≤ ((2*(p*q):ℕ):ℝ)^(1-2*a))
    (win : (1+3*b)*(1+R)+(1-2*a) ≤ (1-b)*B*z) :
    let n := 2*(p*q)
    b^2 * amMass n a ≤ (1-2*a)^2 * ahQ n (ahL n 1 a (2*a)) := by
  intro n
  have hn : 4 ≤ n := by unfold n; omega
  have np : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have pn : 0 ≤ ahB n a := zero_le_one.trans (ahBOne hn ap)
  have sp := sub_nonneg.mpr bu
  have cost : z * (n:ℝ)^(2*a) ≤ n := by
    refine (mul_le_mul_of_nonneg_right power (by positivity : 0 ≤ (n:ℝ)^(2*a))).trans_eq ?_
    change (n:ℝ)^(1-2*a)*(n:ℝ)^(2*a) = n
    rw [← Real.rpow_add np,sub_add_cancel,Real.rpow_one]
  have fee : ((1+3*b)*(1+R)+(1-2*a))*(n:ℝ)^(2*a) ≤ (1-b)*ahB 2 a*(n:ℝ) := by
    refine (mul_le_mul_of_nonneg_right win (by positivity : 0 ≤ (n:ℝ)^(2*a))).trans ?_
    rw [mul_assoc ((1-b)*B)]
    exact (mul_le_mul_of_nonneg_left cost (mul_nonneg sp pp)).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left base sp) np.le)
  rw [amMass,← mul_pow]
  have bp' : 0 ≤ b * ((n:ℝ)*ahB n a) := by positivity
  refine le_trans (le_of_eq (congrArg (fun t : ℝ => t^2) (max_eq_left bp').symm)) ?_
  refine anSquared ?_ (sub_nonneg.mpr au.le) ?_
  · intro i
    unfold ahL ahPower
    split <;> positivity
  intro j
  have row := asdMix hn (by decide : 1 ≤ 1) (dvd_mul_right 2 (p*q)) ap au bp bu
    (asdRateSum hp hq pg le ap rt) (asdRatePair ap rt) j
  simp only [Nat.cast_one,Real.one_rpow,mul_one,one_mul] at row
  have thin : aoThin n 1 a = ahL n 1 a (2*a) := by
    funext i
    simp [aoThin,ahL]
  rw [thin] at row
  linarith only [row,fee]

theorem asmCredit (hn : 4 ≤ n) (ap : 0 < a) (au : 2*a < 1)
    (lead : c * amMass n a ≤ ahLead n a)
    (first : b^2 * amMass n a ≤ (1-2*a)^2 * ahQ n (ahL n 1 a (2*a))) :
    (b^2-(1-c))*amMass n a ≤ ahMult n a * afPart (n-1) a 1 := by
  have one : afJ a 1 = 1 := by simpa using afJSum ap (show 0 < 1 by decide)
  have ua : 0 < 1-a := by linarith
  have x : ahQ n (ahX n 1 a) ≤ (n:ℝ)^2 / (1-a)^2 := by
    rw [le_div_iff₀ (by positivity)]
    simpa [mul_comm] using (ahXHi hn (d:=1) le_rfl ap au)
  have z := mul_le_mul_of_nonneg_left x (mul_nonneg (sq_nonneg (1-2*a)) (ahVPos hn a))
  rw [ahMult,mul_assoc,ahScale hn,one,one_mul]
  change c * amMass n a ≤ amMass n a - _ at lead
  linarith only [lead,z,first]

theorem asmMiddleScore (hn : 4 ≤ n) (ap : 0 < a) (au : 2*a < 1)
    (lead : c * amMass n a ≤ ahLead n a)
    (first : b^2 * amMass n a ≤ (1-2*a)^2 * ahQ n (ahL n 1 a (2*a)))
    (cu : c ≤ 1) (kp : 1 ≤ k) (hk : k*(k+1) ≤ n-1)
    (pos : ∀ d, 1 ≤ d → d ≤ k → 0 < anGain n ((n-1)/d) 1 d a)
    (tail : 1 / ((1-2*a)*(k:ℝ)^(1-2*a)) ≤ h)
    (win : h*(1-c) < b^2-(1-c)) : 1 < nScore a n := by
  have hp : 0 ≤ h := le_trans (one_div_nonneg.mpr
    (mul_nonneg (sub_nonneg.mpr au.le) (by positivity))) tail
  have h₁ := asmCredit hn ap au lead first
  have cp := sub_nonneg.mpr cu
  have good : 0 < afPart (n-1) a 1 := by
    have z := lt_of_le_of_lt (mul_nonneg (by positivity : 0 ≤ h) cp) win
    exact pos_of_mul_pos_right ((mul_pos z (amMassPos hn ap)).trans_le h₁)
      (by unfold ahMult; positivity)
  have h₂ := aoCharge hn ap au lead cu kp hk pos tail good.le
  apply arScoreOfFirst hn ap
  apply lt_of_mul_lt_mul_left _ (by positivity : 0 ≤ (1-2*a)^2*((n:ℝ)^a)^2)
  unfold ahMult at h₁
  linarith only [h₁,h₂,mul_lt_mul_of_pos_right win (amMassPos hn ap)]


#print axioms asmFirst
#print axioms asmCredit
#print axioms asmMiddleScore
end Pairing.Work.Growth
