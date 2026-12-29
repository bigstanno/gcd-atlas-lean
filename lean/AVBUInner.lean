import AVBHarm
noncomputable section
namespace Pairing.Work.Growth
open Finset Board Filter
open scoped Topology
set_option maxHeartbeats 1800000
variable {q k d h m : ℕ}

private theorem avbProgEq (q : ℕ) (hk : 0 < k) :
    avbProg q k = arH ((6*q-1)/k) (2/3) / ((k:ℝ)^(2/3:ℝ) * avbN q) := by
  rw [avbProg, abHitSum, arH,sum_div]
  refine sum_congr rfl fun i _ => ?_
  rw [avbWeight, Nat.sub_add_cancel (show 1 ≤ k*(i+1) by exact Nat.mul_pos hk (by omega)),
    Nat.cast_mul, Nat.cast_add, Nat.cast_one, Real.mul_rpow (by positivity) (by positivity),
    ahPower, Nat.cast_one, Real.div_rpow (by positivity) (by positivity), Real.one_rpow]
  ring

private theorem avbHLower (hm : 1 ≤ m) :
    3 * ((m:ℝ)+1)^(1/3:ℝ) - 3 ≤ arH m (2/3) := by
  have h := arHLower (K:=1) (m:=m) (by decide) hm
    (show (0:ℝ) < 2/3 by norm_num) (by norm_num)
  have one : arH 1 (2/3) = 1 := by simp [arH,ahPower]
  rw [one,Nat.cast_one,one_add_one_eq_two,show (1:ℝ)-2/3=1/3 by norm_num] at h
  have t : (2:ℝ)^(1/3:ℝ) ≤ 4/3 := by
    apply (pow_le_pow_iff_left₀ (by positivity) (by norm_num : (0:ℝ) ≤ 4/3)
      (by decide : (3:ℕ) ≠ 0)).mp
    rw [← Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2)]
    norm_num
  linarith only [h,t]

private theorem avbNormEq (hq : 0 < q) (hk : 0 < k) :
    3 * ((↑(6*q:ℕ):ℝ) / k)^(1/3:ℝ) / ((k:ℝ)^(2/3:ℝ) * avbN q) = 3 / (k:ℝ) := by
  have kp : (0:ℝ) < k := by positivity
  have np := avbNPos hq
  rw [Real.div_rpow (by positivity) (by positivity)]
  change 3 * (avbN q / (k:ℝ)^(1/3:ℝ)) / _ = _
  have e : (k:ℝ)^(1/3:ℝ) * (k:ℝ)^(2/3:ℝ) = k := by
    rw [← Real.rpow_add kp, show (1:ℝ)/3+2/3=1 by norm_num, Real.rpow_one]
  field_simp
  nlinarith only [e]


private theorem avbProgLower (hk : 0 < k) (hkq : k ≤ 6*q-1) :
    3 / (k:ℝ) - (3 / (k:ℝ)^(2/3:ℝ)) / avbN q ≤ avbProg q k := by
  let m := (6*q-1)/k
  have mp : 1 ≤ m := (Nat.le_div_iff_mul_le hk).mpr (by simp; omega)
  have np := avbNPos (show 0 < q by omega)
  have h : 6*q-1 < (m+1)*k := (Nat.div_lt_iff_lt_mul hk).mp (Nat.lt_succ_self m)
  have mlo : (↑(6*q:ℕ):ℝ)/k ≤ (m:ℝ)+1 :=
    (div_le_iff₀ (by positivity : 0 < (k:ℝ))).mpr
      (by exact_mod_cast (show 6*q ≤ (m+1)*k by omega))
  rw [avbProgEq q hk,← avbNormEq (show 0 < q by omega) hk,div_div (3:ℝ),← sub_div]
  exact div_le_div_of_nonneg_right ((sub_le_sub (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) mlo (by norm_num)) (by norm_num)) le_rfl).trans
    (avbHLower mp)) (by positivity)


private theorem avbInfiniteLeg (hd : 0 < d) :
    3 * avbA d / d = ∑ h ∈ (6:ℕ).divisors, afJ (1/3) h * (3 / (Nat.lcm d h:ℝ)) := by
  rw [avbA,mul_sum,sum_div]
  refine sum_congr rfl fun h hh => ?_
  have := Nat.lcm_pos hd (Nat.pos_of_mem_divisors hh)
  field_simp


def avbuD (q d : ℕ) := (d:ℝ)^(2/3:ℝ) * avbN q

theorem avbuDPos (hq : 0 < q) (hd : 0 < d) : 0 < avbuD q d := by
  unfold avbuD avbN
  positivity

private theorem avbuProg (hq : 0 < q) (hk : 0 < k) :
    3 / (k:ℝ) - avbProg q k ≤ 3 / avbuD q k := by
  have xp := avbNPos hq
  by_cases h : k ≤ 6*q-1
  · have b := avbProgLower hk h
    rw [div_div (3:ℝ)] at b
    unfold avbuD
    linarith only [b]
  have nn : 0 ≤ avbProg q k := by
    refine sum_nonneg fun i _ => ?_
    have := avbWeightNN q i
    unfold abHit
    split <;> positivity
  have u : avbuD q k ≤ k := by
    unfold avbuD avbN
    refine (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity)
      (show (↑(6*q:ℕ):ℝ) ≤ k by exact_mod_cast (by omega : 6*q ≤ k))
      (by norm_num : (0:ℝ) ≤ 1/3)) (by positivity)).trans_eq ?_
    rw [← Real.rpow_add (by positivity),show (2:ℝ)/3+1/3=1 by ring,Real.rpow_one]
  exact (sub_le_self _ nn).trans (div_le_div_of_nonneg_left (by norm_num) (avbuDPos hq hk) u)

private theorem avbuCost (hd : 0 < d) (hdq : d ≤ 6*q-1) (dk : d ≤ k) :
    3 / (k:ℝ) - (avbProg q k - avbProg q (Nat.lcm k q)) ≤ 21 / avbuD q d := by
  have hq : 0 < q := by omega
  have xp := avbNPos hq
  have u : avbuD q d ≤ (↑(6*q:ℕ):ℝ) := by
    unfold avbuD avbN
    refine (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow (by positivity)
      (show (d:ℝ) ≤ ↑(6*q:ℕ) by exact_mod_cast (by omega : d ≤ 6*q))
      (by norm_num : (0:ℝ) ≤ 2/3)) (by positivity)).trans_eq ?_
    rw [← Real.rpow_add (by positivity),show (2:ℝ)/3+1/3=1 by ring,Real.rpow_one]
  have le : avbuD q d ≤ avbuD q k := mul_le_mul_of_nonneg_right (Real.rpow_le_rpow
    (by positivity) (by exact_mod_cast dk) (by norm_num)) xp.le
  have a := (avbuProg hq (hd.trans_le dk)).trans
    (div_le_div_of_nonneg_left (by norm_num) (avbuDPos hq hd) le)
  have b : avbProg q (Nat.lcm k q) ≤ 18 / avbuD q d := by
    have pos := Nat.lcm_pos (hd.trans_le dk) hq
    refine (avbProgUpper hq pos).trans ?_
    have l : (q:ℝ) ≤ Nat.lcm k q := by exact_mod_cast Nat.le_of_dvd pos (Nat.dvd_lcm_right k q)
    push_cast at u
    apply (div_le_div_iff₀ (by positivity) (avbuDPos hq hd)).mpr
    linarith only [l,u]
  simp only [div_eq_mul_inv] at a b ⊢
  linarith only [a,b]

theorem avbuInner (hd : 0 < d) (hdq : d ≤ 6*q-1) :
    3 * avbA d / d - avbInner q d ≤ 126 / avbuD q d := by
  have hq : 0 < q := by omega
  have ha : (0:ℝ) < 1/3 := by norm_num
  rw [avbInfiniteLeg hd,avbInnerEq,← sum_sub_distrib]
  refine le_trans (b:=∑ h ∈ (6:ℕ).divisors, afJ (1/3) h * (21 / avbuD q d))
    (sum_le_sum fun h hh => ?_) ?_
  · have hp := Nat.pos_of_mem_divisors hh
    rw [← mul_sub]
    exact mul_le_mul_of_nonneg_left
      (avbuCost hd hdq (Nat.le_of_dvd (Nat.lcm_pos hd hp) (Nat.dvd_lcm_left d h)))
      (afJPos ha hp).le
  · rw [← sum_mul,afJSum ha (by decide : 0 < 6),Nat.cast_ofNat]
    have z := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 6)
      (by norm_num : (2:ℝ)*(1/3) ≤ 1)
    rw [Real.rpow_one] at z
    have := avbuDPos hq hd
    exact (mul_le_mul_of_nonneg_right z (by positivity : (0:ℝ) ≤ 21 / avbuD q d)).trans_eq
      (by ring)

#print axioms avbuInner
end Pairing.Work.Growth
