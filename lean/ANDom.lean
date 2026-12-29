import ANZone
import ANFirst
noncomputable section
namespace Pairing.Work.Growth
open Finset
set_option maxHeartbeats 2100000
variable {n d e r g : ℕ} {a : ℝ}

variable {c h : ℝ} {k : ℕ}

theorem anAdverse (hn : 4 ≤ n) (ap : 0 < a)
    (au : 2*a < 1) (lead : c * amMass n a ≤ ahLead n a) (cu : c ≤ 1)
    (kp : 1 ≤ k) (pos : ∀ d, 1 ≤ d → d ≤ k → 0 < afPart (n-1) a d)
    (tail : 1 / ((1-2*a)*(k:ℝ)^(1-2*a)) ≤ h)
    {S : Finset ℕ} (ss : S ⊆ Icc 1 (n-1)) :
    -(h*((1-c)*amMass n a)) ≤ ahMult n a * ahNet n a S := by
  let V := S.filter (fun i => k < i)
  have sub : V ⊆ Icc (k+1) (n-1) := by
    intro i hi
    have e := mem_filter.mp hi
    exact mem_Icc.mpr ⟨e.2,(mem_Icc.mp (ss e.1)).2⟩
  have w : (∑ i ∈ V, afJ a i/(i:ℝ)^2) ≤ h := by
    refine le_trans ?_ ((amTail (m:=n-1) ap au kp).trans tail)
    refine sum_le_sum_of_subset_of_nonneg sub (fun i hi _ => ?_)
    exact div_nonneg (afJPos ap (le_trans (by omega) (mem_Icc.mp hi).1)).le (sq_nonneg _)
  have bound := sum_le_sum (s:=V) fun i hi =>
    amBare hn (mem_Icc.mp (ss (mem_filter.mp hi).1)).1 ap au lead
  rw [sum_neg_distrib,← sum_mul,← mul_sum] at bound
  have neg : -(h*((1-c)*amMass n a)) ≤ ahMult n a * ahNet n a V :=
    (neg_le_neg (mul_le_mul_of_nonneg_right w
      (mul_nonneg (sub_nonneg.mpr cu) (amMassPos hn ap).le))).trans bound
  have rest : 0 ≤ ahMult n a * ahNet n a (S \ V) := by
    rw [ahNet,mul_sum]
    apply sum_nonneg
    intro i hi
    obtain ⟨e,f⟩ := mem_sdiff.mp hi
    exact mul_nonneg (by unfold ahMult; positivity) (pos i (mem_Icc.mp (ss e)).1
      (le_of_not_gt fun g => f (mem_filter.mpr ⟨e,g⟩))).le
  have e : ahNet n a S = ahNet n a (S \ V) + ahNet n a V :=
    (sum_sdiff (filter_subset _ _)).symm
  rw [e,mul_add]
  exact neg.trans (le_add_of_nonneg_left rest)


theorem anCredit (hn : 4 ≤ n) (ap : 0 < a) (au : 2*a < 1)
    (lead : c * amMass n a ≤ ahLead n a)
    (first : (948/1000:ℝ)^2 * amMass n a ≤ (1-2*a)^2 * ahQ n (ahL n 1 a (2*a))) :
    ((948/1000:ℝ)^2-(1-c))*amMass n a ≤ ahMult n a * afPart (n-1) a 1 := by
  have one : afJ a 1 = 1 := by simpa using afJSum ap (show 0 < 1 by decide)
  have ua : 0 < 1-a := by linarith
  have x : ahQ n (ahX n 1 a) ≤ (n:ℝ)^2 / (1-a)^2 := by
    rw [le_div_iff₀ (by positivity)]
    simpa [mul_comm] using (ahXHi hn (d:=1) le_rfl ap au)
  have z := mul_le_mul_of_nonneg_left x (mul_nonneg (sq_nonneg (1-2*a)) (ahVPos hn a))
  rw [ahMult,mul_assoc,ahScale hn,one,one_mul]
  change c * amMass n a ≤ amMass n a - _ at lead
  linarith only [lead,z,first]

theorem anDom (hn : 4 ≤ n) (ap : 0 < a) (au : 2*a < 1)
    (lead : c * amMass n a ≤ ahLead n a)
    (first : (948/1000:ℝ)^2 * amMass n a ≤ (1-2*a)^2 * ahQ n (ahL n 1 a (2*a)))
    (cu : c ≤ 1) (kp : 1 ≤ k)
    (pos : ∀ d, 1 ≤ d → d ≤ k → 0 < afPart (n-1) a d)
    (tail : 1 / ((1-2*a)*(k:ℝ)^(1-2*a)) ≤ h)
    (win : 2*h*(1-c) < (948/1000:ℝ)^2-(1-c))
    {K : Finset ℕ} (ks : K ⊆ Icc 1 (n-1)) (one : 1 ∈ K) : ahDom n a K := by
  have h₁ := anCredit hn ap au lead first
  have h₂ := anAdverse hn ap au lead cu kp pos tail (K.erase_subset 1 |>.trans ks)
  rw [ahWorst]
  intro S ss
  have h₃ := anAdverse hn ap au lead cu kp pos tail ss
  have eq : ahNet n a K = afPart (n-1) a 1 + ahNet n a (K.erase 1) :=
    (add_sum_erase _ _ one).symm
  rw [eq]
  apply lt_of_mul_lt_mul_left _ (by unfold ahMult; positivity : 0 ≤ ahMult n a)
  linarith only [h₁,h₂,h₃,mul_lt_mul_of_pos_right win (amMassPos hn ap)]

#print axioms anDom
end Pairing.Work.Growth
