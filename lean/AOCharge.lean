import AOCost
noncomputable section
namespace Pairing.Work.Growth
open Finset
set_option maxHeartbeats 2100000
variable {n d e r g : ℕ} {a : ℝ}

variable {c h : ℝ} {k : ℕ}

theorem aoBare (hn : 4 ≤ n) (hd : 1 ≤ d) (ap : 0 < a) (au : 2*a < 1)
    (lead : c * amMass n a ≤ ahLead n a) :
    (1-2*a)^2*((n:ℝ)^a)^2 * aoCost n d a ≤
      (d:ℝ)^(2*a)/(d:ℝ)^2 * ((1-c)*amMass n a) := by
  have dp : 0 < (d:ℝ) := by exact_mod_cast hd
  have ua : 0 < 1-a := by linarith
  have x : (d:ℝ)^2 * ahQ n (ahX n d a) ≤ (n:ℝ)^2 / (1-a)^2 := by
    rw [le_div_iff₀ (by positivity)]
    linarith only [ahXHi hn hd ap au]
  have u := mul_le_mul_of_nonneg_left x (mul_nonneg (sq_nonneg (1-2*a)) (ahVPos hn a))
  have z : (1-2*a)^2 * ahV n a * ((d:ℝ)^2 * ahQ n (ahX n d a)) ≤ (1-c)*amMass n a := by
    change c * amMass n a ≤ amMass n a - _ at lead
    linarith only [lead,u]
  refine (mul_le_mul_of_nonneg_left (aoCostLe hn d a) (by positivity)).trans ?_
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left z (by positivity))
  rw [mul_assoc, mul_left_comm (((n:ℝ)^a)^2),aoScaledX hd]
  field_simp

theorem aoCharge (hn : 4 ≤ n) (ap : 0 < a) (au : 2*a < 1)
    (lead : c * amMass n a ≤ ahLead n a) (cu : c ≤ 1)
    (kp : 1 ≤ k) (hk : k*(k+1) ≤ n-1)
    (pos : ∀ d, 1 ≤ d → d ≤ k → 0 < anGain n ((n-1)/d) 1 d a)
    (tail : 1 / ((1-2*a)*(k:ℝ)^(1-2*a)) ≤ h)
    (good : 0 ≤ afPart (n-1) a 1) :
    (1-2*a)^2*((n:ℝ)^a)^2 * aoBudget n a ≤ h*((1-c)*amMass n a) := by
  have sub : Icc (k+1) (n-1) ⊆ Icc 2 (n-1) := by
    intro i hi
    rw [mem_Icc] at hi ⊢
    omega
  have eq : (∑ i ∈ Icc (k+1) (n-1), aoCost n i a) =
      ∑ i ∈ Icc 2 (n-1), aoCost n i a := by
    apply sum_subset sub
    intro i hi ho
    rw [mem_Icc] at hi ho
    exact aoZero (by omega) (by omega) hk (pos i (by omega) (by omega))
  have bd := sum_le_sum (s:=Icc (k+1) (n-1)) fun i hi =>
    aoBare hn (d:=i) (by have := (mem_Icc.mp hi).1; omega) ap au lead
  rw [← mul_sum, ← sum_mul] at bd
  rw [aoFlat,max_eq_right (neg_nonpos.mpr good),mul_zero,zero_add,← eq]
  exact bd.trans (mul_le_mul_of_nonneg_right ((aoTail ap au kp).trans tail)
    (mul_nonneg (sub_nonneg.mpr cu) (amMassPos hn ap).le))

theorem aoDom (hn : 4 ≤ n) (ap : 0 < a) (au : 2*a < 1)
    (lead : c * amMass n a ≤ ahLead n a)
    (first : (948/1000:ℝ)^2 * amMass n a ≤ (1-2*a)^2 * ahQ n (ahL n 1 a (2*a)))
    (cu : c ≤ 1) (kp : 1 ≤ k) (hk : k*(k+1) ≤ n-1)
    (pos : ∀ d, 1 ≤ d → d ≤ k → 0 < anGain n ((n-1)/d) 1 d a)
    (tail : 1 / ((1-2*a)*(k:ℝ)^(1-2*a)) ≤ h)
    (win : 2*h*(1-c) < (948/1000:ℝ)^2-(1-c))
    {K : Finset ℕ} (ks : K ⊆ Icc 1 (n-1)) (one : 1 ∈ K) : aoWins n a K := by
  have hp : 0 ≤ h := le_trans (one_div_nonneg.mpr
    (mul_nonneg (sub_nonneg.mpr au.le) (by positivity))) tail
  have h₁ := anCredit hn ap au lead first
  have cp := sub_nonneg.mpr cu
  have good : 0 < afPart (n-1) a 1 := by
    have z := lt_of_le_of_lt (mul_nonneg (by positivity : 0 ≤ 2*h) cp) win
    exact pos_of_mul_pos_right ((mul_pos z (amMassPos hn ap)).trans_le h₁)
      (by unfold ahMult; positivity)
  have h₂ := aoCharge hn ap au lead cu kp hk pos tail good.le
  apply aoCover hn ap ks one
  apply lt_of_mul_lt_mul_left _ (by positivity : 0 ≤ (1-2*a)^2*((n:ℝ)^a)^2)
  unfold ahMult at h₁
  linarith only [h₁,h₂,mul_lt_mul_of_pos_right win (amMassPos hn ap)]

#print axioms aoCharge
#print axioms aoDom
end Pairing.Work.Growth
