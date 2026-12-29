import AMLead
import AMTail
noncomputable section
namespace Pairing.Work.Growth
open Finset
set_option maxHeartbeats 2500000
variable {a b : ℝ} {n d q : ℕ}

variable {k : ℕ} {c h : ℝ}

theorem amPrefix (hn : 4 ≤ n) (card : n.divisors.card ≤ 8) (ap : 0 < a)
    (au : 2*a < 1) (lead : c * amMass n a ≤ ahLead n a)
    (cut : 32*(k:ℝ)^(1-2*a) ≤ c*(n:ℝ)^(1-2*a)) (hd : 1 ≤ d) (dk : d ≤ k) :
    0 ≤ ahMult n a * afPart (n-1) a d := by
  have cost := amFee hn ap d ((mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow (Nat.cast_nonneg d) (by exact_mod_cast dk : (d:ℝ) ≤ k)
      (sub_nonneg.mpr au.le)) (by norm_num : (0:ℝ) ≤ 32)).trans cut)
  have jp : 0 ≤ afJ a d/(d:ℝ)^2 := div_nonneg (afJPos ap hd).le (sq_nonneg _)
  refine le_trans ?_ (ahIndividual hn hd card ap au)
  linarith only [mul_le_mul_of_nonneg_left (cost.trans lead) jp]

theorem amFirst (hn : 4 ≤ n) (card : n.divisors.card ≤ 8) (ap : 0 < a)
    (au : 2*a < 1) (lead : c * amMass n a ≤ ahLead n a)
    (fee : 32 ≤ b*(n:ℝ)^(1-2*a)) :
    (c-b)*amMass n a ≤ ahMult n a * afPart (n-1) a 1 := by
  have cost := amFee (c:=b) hn ap 1 (by simpa using fee)
  have one : afJ a 1 = 1 := by simpa using afJSum ap (by decide : 0 < 1)
  have t := ahIndividual hn (by decide : 1 ≤ 1) card ap au
  simp only [Nat.cast_one,Real.one_rpow,mul_one,one,one_pow,div_one,one_mul] at cost t
  linarith only [cost,t,lead]

theorem amAdverse (hn : 4 ≤ n) (card : n.divisors.card ≤ 8) (ap : 0 < a)
    (au : 2*a < 1) (lead : c * amMass n a ≤ ahLead n a) (cu : c ≤ 1)
    (kp : 1 ≤ k) (cut : 32*(k:ℝ)^(1-2*a) ≤ c*(n:ℝ)^(1-2*a))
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
    exact amPrefix hn card ap au lead cut (mem_Icc.mp (ss e)).1
      (le_of_not_gt fun g => f (mem_filter.mpr ⟨e,g⟩))
  have e : ahNet n a S = ahNet n a (S \ V) + ahNet n a V :=
    (sum_sdiff (filter_subset _ _)).symm
  rw [e,mul_add]
  exact neg.trans (le_add_of_nonneg_left rest)

theorem amDom (hn : 4 ≤ n) (card : n.divisors.card ≤ 8) (ap : 0 < a)
    (au : 2*a < 1) (gap : (n:ℝ)^2 * (1-2*a)^2 ≤ ahPop n * (1-a)^4 * (1-c))
    (cu : c ≤ 1) (kp : 1 ≤ k)
    (cut : 32*(k:ℝ)^(1-2*a) ≤ c*(n:ℝ)^(1-2*a))
    (fee : 32 ≤ b*(n:ℝ)^(1-2*a)) (tail : 1 / ((1-2*a)*(k:ℝ)^(1-2*a)) ≤ h)
    (win : 2*h*(1-c) < c-b) {K : Finset ℕ} (ks : K ⊆ Icc 1 (n-1)) (one : 1 ∈ K) :
    ahDom n a K := by
  have lead := amLead hn ap au gap
  have h₁ := amFirst hn card ap au lead fee
  have h₂ := amAdverse hn card ap au lead cu kp cut tail (K.erase_subset 1 |>.trans ks)
  rw [ahWorst]
  intro S ss
  have h₃ := amAdverse hn card ap au lead cu kp cut tail ss
  have eq : ahNet n a K = afPart (n-1) a 1 + ahNet n a (K.erase 1) :=
    (add_sum_erase _ _ one).symm
  rw [eq]
  apply lt_of_mul_lt_mul_left _ (by unfold ahMult; positivity : 0 ≤ ahMult n a)
  linarith only [h₁,h₂,h₃,mul_lt_mul_of_pos_right win (amMassPos hn ap)]

#print axioms amDom
end Pairing.Work.Growth
