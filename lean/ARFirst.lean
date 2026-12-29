import ARScore
import APBand
noncomputable section
namespace Pairing.Work.Growth
open Finset Board
set_option maxHeartbeats 2100000
variable {n d e r g : ℕ} {a : ℝ}

variable {c h : ℝ} {k : ℕ}
theorem arFirst {p q : ℕ} {a : ℝ} (hp : p.Prime) (hq : q.Prime) (pg : 3 ≤ p)
    (le : p ≤ q) (size : 10^8 ≤ 2*(p*q)) (lo : 3/8 ≤ a) (hi : a ≤ 2/5) :
    let n := 2*(p*q)
    (88/100:ℝ)^2 * amMass n a ≤ (1-2*a)^2 * ahQ n (ahL n 1 a (2*a)) := by
  intro n
  have hn : 4 ≤ n := by unfold n; omega
  have np : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have h : (10:ℝ)^8 ≤ n := by exact_mod_cast size
  have root : (199/5) ≤ (n:ℝ)^(1-2*a) := by
    apply amRoot (by linarith) (by norm_num : (0:ℝ) ≤ (199/5)) 1 5 (by decide)
    · rw [pow_one]
      linarith
    · push_cast
      linarith
  have cost : (199/5) * (n:ℝ)^(2*a) ≤ n := by
    refine (mul_le_mul_of_nonneg_right root (by positivity : 0 ≤ (n:ℝ)^(2*a))).trans_eq ?_
    rw [← Real.rpow_add np,sub_add_cancel,Real.rpow_one]
  have base : 4/3 ≤ ahB n a := aoWideBase hp hq lo
  have rates : (∑ e ∈ n.divisors, anRate e a) + (1-2*a) ≤ 6+1/4 :=
    add_le_add (aoWideRateSum hp hq pg le (by linarith : 0 < a) (by linarith)) (by linarith)
  have bp : 0 < ahB n a := by linarith
  rw [amMass,← mul_pow]
  have bp' : 0 ≤ (88/100:ℝ) * ((n:ℝ)*ahB n a) := by positivity
  refine le_trans (le_of_eq (congrArg (fun t : ℝ => t^2) (max_eq_left bp').symm)) ?_
  refine anSquared ?_ (by linarith) ?_
  · intro i
    unfold ahL ahPower
    split <;> positivity
  intro j
  have row := anLineSharp hn (by decide : 1 ≤ 1) (by linarith : 0 < a) (by linarith) j
  simp only [Nat.cast_one,Real.one_rpow,mul_one,one_mul] at row
  linarith only [row,cost,np,mul_le_mul_of_nonneg_left base np.le,
    mul_le_mul_of_nonneg_right rates (show 0 ≤ (n:ℝ)^(2*a) by positivity)]

theorem arCredit (hn : 4 ≤ n) (ap : 0 < a) (au : 2*a < 1)
    (lead : c * amMass n a ≤ ahLead n a)
    (first : (88/100:ℝ)^2 * amMass n a ≤ (1-2*a)^2 * ahQ n (ahL n 1 a (2*a))) :
    ((88/100:ℝ)^2-(1-c))*amMass n a ≤ ahMult n a * afPart (n-1) a 1 := by
  have one : afJ a 1 = 1 := by simpa using afJSum ap (show 0 < 1 by decide)
  have ua : 0 < 1-a := by linarith
  have x : ahQ n (ahX n 1 a) ≤ (n:ℝ)^2 / (1-a)^2 := by
    rw [le_div_iff₀ (by positivity)]
    simpa [mul_comm] using (ahXHi hn (d:=1) le_rfl ap au)
  have z := mul_le_mul_of_nonneg_left x (mul_nonneg (sq_nonneg (1-2*a)) (ahVPos hn a))
  rw [ahMult,mul_assoc,ahScale hn,one,one_mul]
  change c * amMass n a ≤ amMass n a - _ at lead
  linarith only [lead,z,first]

theorem arMiddleScore (hn : 4 ≤ n) (ap : 0 < a) (au : 2*a < 1)
    (lead : c * amMass n a ≤ ahLead n a)
    (first : (88/100:ℝ)^2 * amMass n a ≤ (1-2*a)^2 * ahQ n (ahL n 1 a (2*a)))
    (cu : c ≤ 1) (kp : 1 ≤ k) (hk : k*(k+1) ≤ n-1)
    (pos : ∀ d, 1 ≤ d → d ≤ k → 0 < anGain n ((n-1)/d) 1 d a)
    (tail : 1 / ((1-2*a)*(k:ℝ)^(1-2*a)) ≤ h)
    (win : h*(1-c) < (88/100:ℝ)^2-(1-c)) : 1 < nScore a n := by
  have hp : 0 ≤ h := le_trans (one_div_nonneg.mpr
    (mul_nonneg (sub_nonneg.mpr au.le) (by positivity))) tail
  have h₁ := arCredit hn ap au lead first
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


#print axioms arFirst
#print axioms arMiddleScore
end Pairing.Work.Growth
