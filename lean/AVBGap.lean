import AVBExact

noncomputable section
namespace Pairing.Work.Growth
open Finset Board Filter
open scoped Topology
set_option maxHeartbeats 1800000
variable {q k d h m : ℕ}

/-- Loss in the progression sum from the first unit interval, when the
progression is nonempty. -/
private theorem avbProgGap (hk : 0 < k) (hkq : k ≤ 6*q-1) :
    2 / ((k:ℝ)^(2/3:ℝ) * avbN q) ≤ 3 / (k:ℝ) - avbProg q k := by
  let r := (6*q-1)/k
  have hp : 1 ≤ r := (Nat.le_div_iff_mul_le hk).mpr (by rwa [one_mul])
  have np := avbNPos (show 0 < q by omega)
  have b := arHUpper (K:=1) (m:=r) (by decide) hp
    (show (0:ℝ) < 2/3 by norm_num) (by norm_num)
  rw [show arH 1 (2/3) = 1 by simp [arH,ahPower],Nat.cast_one,Real.one_rpow,
    show (1:ℝ)-2/3=1/3 by norm_num] at b
  have e : avbProg q k = arH r (2/3) / ((k:ℝ)^(2/3:ℝ) * avbN q) := by
    rw [avbProg,abHitSum,arH,sum_div]
    refine sum_congr rfl fun i _ => ?_
    rw [avbWeight,Nat.sub_add_cancel (Nat.mul_pos hk (Nat.succ_pos i)),
      Nat.cast_mul,Nat.cast_succ,Real.mul_rpow (by positivity) (by positivity),
      ahPower,Nat.cast_one,Real.div_rpow (by positivity) (by positivity),Real.one_rpow]
    ring
  have le : (r:ℝ) ≤ (↑(6*q:ℕ):ℝ)/k :=
    Nat.cast_div_le.trans (div_le_div_of_nonneg_right
      (by exact_mod_cast Nat.sub_le (6*q) 1) (by positivity))
  have u := Real.rpow_le_rpow (by positivity) le (by norm_num : (0:ℝ) ≤ 1/3)
  rw [Real.div_rpow (by positivity) (by positivity)] at u
  change (r:ℝ)^(1/3:ℝ) ≤ avbN q / (k:ℝ)^(1/3:ℝ) at u
  have z : (k:ℝ)^(1/3:ℝ) * (k:ℝ)^(2/3:ℝ) = k := by
    rw [← Real.rpow_add (by positivity),show (1:ℝ)/3+2/3=1 by norm_num, Real.rpow_one]
  rw [e,le_sub_iff_add_le,← add_div,div_le_iff₀ (by positivity)]
  refine le_trans (show 2 + arH r (2/3) ≤ 3 * (avbN q / (k:ℝ)^(1/3:ℝ)) by
    linarith only [b,u]) (le_of_eq ?_)
  field_simp
  nlinarith only [z]

private theorem avbInfiniteLeg (hd : 0 < d) :
    3 * avbA d / d = ∑ h ∈ (6:ℕ).divisors, afJ (1/3) h * (3 / (Nat.lcm d h:ℝ)) := by
  rw [avbA,mul_sum,sum_div]
  refine sum_congr rfl fun h hh => ?_
  have := Nat.lcm_pos hd (Nat.pos_of_mem_divisors hh)
  field_simp

private theorem avbLegGap (hd : 0 < d) (hdq : d ≤ 6*q-1) :
    3 / (d:ℝ) ≤ 3 * avbA d / d ∧
      2 / ((d:ℝ)^(2/3:ℝ) * avbN q) ≤ 3 * avbA d / d - avbInner q d := by
  have hq : 0 < q := by omega
  have ha : (0:ℝ) < 1/3 := by norm_num
  have one : 1 ∈ (6:ℕ).divisors := by simp
  rw [avbInfiniteLeg hd,avbInnerEq,← sum_sub_distrib]
  have nn (k : ℕ) : 0 ≤ avbProg q k := by
    refine sum_nonneg fun i _ => ?_
    have := avbWeightNN q i
    unfold abHit
    split <;> positivity
  constructor
  · refine le_trans ?_ (single_le_sum (fun h hh => mul_nonneg
      (afJPos ha (Nat.pos_of_mem_divisors hh)).le (by positivity)) one)
    simp only [avmJOne ha,one_mul,Nat.lcm_one_right,le_refl]
  · refine le_trans ?_ (single_le_sum (fun h hh => sub_nonneg.mpr
      (mul_le_mul_of_nonneg_left
        ((sub_le_self _ (nn _)).trans (avbProgUpper hq (Nat.lcm_pos hd (Nat.pos_of_mem_divisors hh))))
        (afJPos ha (Nat.pos_of_mem_divisors hh)).le)) one)
    simp only [avmJOne ha,one_mul,Nat.lcm_one_right]
    exact (avbProgGap hd hdq).trans (sub_le_sub le_rfl (sub_le_self _ (nn _)))

private theorem avbTermGap (hd : 0 < d) (hdq : d ≤ 6*q-1) :
    6 / avbN q * (afJ (1/3) d / (d:ℝ)^(5/3:ℝ)) ≤
      afJ (1/3) d * (3 * avbA d / d)^2 - avbTerm q d := by
  obtain ⟨u,v⟩ := avbLegGap hd hdq
  have nn := avbInnerNN q d
  have xp : 0 ≤ avbN q := by unfold avbN; positivity
  have r := mul_le_mul v (u.trans (le_add_of_nonneg_right nn))
    (by positivity : (0:ℝ) ≤ 3 / d) (le_trans (by positivity) v)
  have j := afJPos (by norm_num : (0:ℝ) < 1/3) hd
  have t : (d:ℝ)^(5/3:ℝ) = (d:ℝ)^(2/3:ℝ) * d := by
    rw [show (5:ℝ)/3=2/3+1 by norm_num,Real.rpow_add (by positivity),Real.rpow_one]
  rw [avbTerm,avbOffEq,t]
  have s : 0 ≤ ∑ i ∈ range (6*q-1), avbOne q d i ^ 2 :=
    sum_nonneg fun _ _ => sq_nonneg _
  refine le_trans (le_of_eq ?_) ((mul_le_mul_of_nonneg_left r j.le).trans ?_)
  · ring
  · nlinarith only [mul_nonneg j.le s]

/-- A lower bound for the deficit, retaining all divisors instead of the
first one alone. No residue class assumption is used. -/
theorem avbFiniteGap (hq : q.Prime) :
    6 / avbN q * (∑ d ∈ Icc 1 (6*q-1), afJ (1/3) d / (d:ℝ)^(5/3:ℝ)) ≤
      avbClosed - aufOrdinary q (1/3) := by
  rw [← avbExact,avbLimit,avbExpansion hq,tsum_eq_sum (f:=avbTerm q) (s:=Icc 1 (6*q-1))
    (fun _ hd => avbTermOutside hd),mul_sum]
  have h := avbSummable.sum_le_tsum (Icc 1 (6*q-1)) (by
    intro d _
    rcases eq_or_ne d 0 with rfl|hd
    · simp
    exact mul_nonneg (afJPos (by norm_num : (0:ℝ) < 1/3) (Nat.pos_of_ne_zero hd)).le
      (sq_nonneg _))
  refine le_trans ?_ (sub_le_sub h le_rfl)
  rw [← sum_sub_distrib]
  exact sum_le_sum fun _ hd => avbTermGap (mem_Icc.mp hd).1 (mem_Icc.mp hd).2

#print axioms avbFiniteGap
end Pairing.Work.Growth
