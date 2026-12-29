import AUBMain

noncomputable section
namespace Pairing.Work.Growth
open Finset Board Filter
open scoped Topology
set_option maxHeartbeats 1800000
variable {q k d h m : ℕ}

/-- Cubic normalization of one leg. -/
def avbN (q : ℕ) := (↑(6*q:ℕ):ℝ)^(1/3:ℝ)

def avbWeight (q i : ℕ) := 1 / ((↑(i+1:ℕ):ℝ)^(2/3:ℝ) * avbN q)

def avbProg (q k : ℕ) :=
  ∑ i ∈ range (6*q-1), avbWeight q i * abHit k i

theorem avbNPos (hq : 0 < q) : 0 < avbN q := by unfold avbN; positivity

theorem avbNGrow : Tendsto avbN atTop atTop := by
  have grow : Tendsto (fun q : ℕ => (↑(6*q:ℕ):ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp
      (tendsto_atTop_mono (f:=id) (fun q => (show q ≤ 6*q by omega)) tendsto_id)
  exact (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/3)).comp grow

private theorem avbProgEq (q : ℕ) (hk : 0 < k) :
    avbProg q k = arH ((6*q-1)/k) (2/3) / ((k:ℝ)^(2/3:ℝ) * avbN q) := by
  rw [avbProg, abHitSum, arH,sum_div]
  refine sum_congr rfl fun i _ => ?_
  rw [avbWeight, Nat.sub_add_cancel (show 1 ≤ k*(i+1) by exact Nat.mul_pos hk (by omega)),
    Nat.cast_mul, Nat.cast_add, Nat.cast_one, Real.mul_rpow (by positivity) (by positivity),
    ahPower, Nat.cast_one, Real.div_rpow (by positivity) (by positivity), Real.one_rpow]
  ring

private theorem avbHUpper (m : ℕ) : arH m (2/3) ≤ 3 * (m:ℝ)^(1/3:ℝ) := by
  cases m with
  | zero => simp [arH]
  | succ m =>
    have h := arHUpper (K:=1) (m:=m+1) (by decide) (by omega)
      (show (0:ℝ) < 2/3 by norm_num) (by norm_num)
    have one : arH 1 (2/3) = 1 := by simp [arH,ahPower]
    rw [one,Nat.cast_one,Real.one_rpow,show (1:ℝ)-2/3=1/3 by norm_num] at h
    linarith only [h]

private theorem avbHLower (hm : 1 ≤ m) :
    3 * ((m:ℝ)+1)^(1/3:ℝ) - 3 * (2:ℝ)^(1/3:ℝ) ≤ arH m (2/3) := by
  have h := arHLower (K:=1) (m:=m) (by decide) hm
    (show (0:ℝ) < 2/3 by norm_num) (by norm_num)
  have one : arH 1 (2/3) = 1 := by simp [arH,ahPower]
  rw [one,Nat.cast_one,one_add_one_eq_two,show (1:ℝ)-2/3=1/3 by norm_num] at h
  linarith only [h]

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

theorem avbProgUpper (hq : 0 < q) (hk : 0 < k) :
    avbProg q k ≤ 3 / (k:ℝ) := by
  have np := avbNPos hq
  have m : (↑((6*q-1)/k:ℕ):ℝ) ≤ (↑(6*q:ℕ):ℝ)/k :=
    Nat.cast_div_le.trans (div_le_div_of_nonneg_right
      (by exact_mod_cast Nat.sub_le (6*q) 1) (by positivity))
  rw [avbProgEq q hk,← avbNormEq hq hk]
  exact div_le_div_of_nonneg_right ((avbHUpper _).trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow (by positivity) m (by norm_num)) (by norm_num))) (by positivity)

private theorem avbProgLower (hk : 0 < k) (hkq : k < q) :
    3 / (k:ℝ) - (3 * (2:ℝ)^(1/3:ℝ) / (k:ℝ)^(2/3:ℝ)) / avbN q ≤ avbProg q k := by
  let m := (6*q-1)/k
  have mp : 1 ≤ m := (Nat.le_div_iff_mul_le hk).mpr (by simp; omega)
  have np := avbNPos (hk.trans hkq)
  have h : 6*q-1 < (m+1)*k := (Nat.div_lt_iff_lt_mul hk).mp (Nat.lt_succ_self m)
  have mlo : (↑(6*q:ℕ):ℝ)/k ≤ (m:ℝ)+1 :=
    (div_le_iff₀ (by positivity : 0 < (k:ℝ))).mpr
      (by exact_mod_cast (show 6*q ≤ (m+1)*k by omega))
  rw [avbProgEq q hk,← avbNormEq (hk.trans hkq) hk,div_div (3 * (2:ℝ)^(1/3:ℝ)),← sub_div]
  exact div_le_div_of_nonneg_right ((sub_le_sub (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) mlo (by norm_num)) (by norm_num)) le_rfl).trans
    (avbHLower mp)) (by positivity)

theorem avbProgLimit (hk : 0 < k) :
    Tendsto (fun q => avbProg q k) atTop (𝓝 (3 / (k:ℝ))) := by
  have small : Tendsto (fun q => (3 * (2:ℝ)^(1/3:ℝ) / (k:ℝ)^(2/3:ℝ)) / avbN q)
      atTop (𝓝 0) := tendsto_const_nhds.div_atTop avbNGrow
  have low := tendsto_const_nhds (x:=3/(k:ℝ)) |>.sub small
  rw [sub_zero] at low
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' low tendsto_const_nhds
    ((eventually_gt_atTop k).mono fun _ h => avbProgLower hk h)
    ((eventually_gt_atTop 0).mono fun _ h => avbProgUpper h hk)

#print axioms avbProgUpper
#print axioms avbProgLimit
end Pairing.Work.Growth
