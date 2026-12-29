import AVBBase
import AVBProg

noncomputable section
namespace Pairing.Work.Growth
open Finset Board Filter
open scoped Topology
set_option maxHeartbeats 1800000
variable {q k d h m : ℕ}

/-- Restricted leg in the divisor-d square. Labels start at 1. -/
def avbOne (q d i : ℕ) : ℝ :=
  if q ∣ i+1 then 0
  else avbWeight q i * abHit d i * (Nat.gcd (i+1) 6 : ℝ)^(2/3:ℝ)

def avbInner (q d : ℕ) := ∑ i ∈ range (6*q-1), avbOne q d i

theorem avbWeightNN (q i : ℕ) : 0 ≤ avbWeight q i := by
  unfold avbWeight avbN
  positivity

theorem avbOneNN (q d i : ℕ) : 0 ≤ avbOne q d i := by
  have := avbWeightNN q i
  unfold avbOne abHit
  split_ifs <;> positivity

theorem avbInnerNN (q d : ℕ) : 0 ≤ avbInner q d :=
  sum_nonneg fun i _ => avbOneNN q d i

private theorem avbOneCap (q d i : ℕ) :
    avbOne q d i ≤ 6 * (avbWeight q i * abHit d i) := by
  have nn : 0 ≤ avbWeight q i * abHit d i := by
    have := avbWeightNN q i
    unfold abHit
    split <;> positivity
  rw [avbOne]
  split
  · positivity
  rw [mul_comm]
  apply mul_le_mul_of_nonneg_right _ nn
  have h : (Nat.gcd (i+1) 6 : ℝ) ≤ 6 := by
    exact_mod_cast Nat.gcd_le_right (i+1) (show 0 < 6 by decide)
  exact (Real.rpow_le_rpow (by positivity) h (by norm_num : (0:ℝ) ≤ 2/3)).trans
    ((Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 6)
      (by norm_num : (2:ℝ)/3 ≤ 1)).trans_eq (Real.rpow_one _))

theorem avbOneBound (hq : 0 < q) (d i : ℕ) : avbOne q d i ≤ 6 / avbN q := by
  refine (avbOneCap q d i).trans ?_
  have np := avbNPos hq
  rw [abHit]
  split
  · rw [mul_one, avbWeight, ← mul_div_assoc, mul_one]
    exact div_le_div_of_nonneg_left (by norm_num) np (le_mul_of_one_le_left np.le
      (Real.one_le_rpow (by exact_mod_cast Nat.succ_pos i) (by norm_num)))
  · rw [mul_zero,mul_zero]
    positivity

theorem avbInnerBound (hq : 0 < q) (hd : 0 < d) : avbInner q d ≤ 18 / (d:ℝ) := by
  refine (sum_le_sum (s:=range (6*q-1)) fun i _ => avbOneCap q d i).trans ?_
  rw [← mul_sum]
  exact (mul_le_mul_of_nonneg_left (avbProgUpper hq hd) (by norm_num : (0:ℝ) ≤ 6)).trans_eq
    (by ring)

private theorem avbProgOmit (hk : 0 < k) :
    Tendsto (fun q => avbProg q (Nat.lcm k q)) atTop (𝓝 0) := by
  have lim : Tendsto (fun q : ℕ => 3 / (q:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds lim
    (Eventually.of_forall (fun q => ?_)) ((eventually_gt_atTop 0).mono fun q hq => ?_)
  · refine sum_nonneg fun i _ => ?_
    have := avbWeightNN q i
    unfold abHit
    split <;> positivity
  · refine (avbProgUpper hq (Nat.lcm_pos hk hq)).trans
      (div_le_div_of_nonneg_left (by norm_num) (by positivity) ?_)
    exact_mod_cast Nat.le_of_dvd (Nat.lcm_pos hk hq) (Nat.dvd_lcm_right k q)

private theorem avbGcd (i : ℕ) :
    (Nat.gcd (i+1) 6 : ℝ)^(2/3:ℝ) =
      ∑ h ∈ (6:ℕ).divisors, afJ (1/3) h * abHit h i := by
  have pos := Nat.gcd_pos_of_pos_right (i+1) (show 0 < 6 by decide)
  have eq : (Nat.gcd (i+1) 6).divisors =
      (6:ℕ).divisors.filter (fun h => h ∣ i+1) := by
    ext h
    simp only [Nat.mem_divisors, Nat.dvd_gcd_iff, mem_filter]
    exact ⟨fun e => ⟨⟨e.1.2,by decide⟩,e.1.1⟩,fun e => ⟨⟨e.2,e.1.1⟩,pos.ne'⟩⟩
  rw [show (2:ℝ)/3 = 2*(1/3) by ring, ← afJSum (by norm_num : (0:ℝ) < 1/3) pos, eq,
    sum_filter]
  simp only [abHit,mul_ite,mul_one,mul_zero]

private theorem avbOneEq (q d i : ℕ) :
    avbOne q d i = ∑ h ∈ (6:ℕ).divisors, afJ (1/3) h *
      (avbWeight q i * abHit (Nat.lcm d h) i -
       avbWeight q i * abHit (Nat.lcm (Nat.lcm d h) q) i) := by
  unfold avbOne
  rw [avbGcd,mul_sum]
  by_cases hq : q ∣ i+1
  · simp [abHit,hq,Nat.lcm_dvd_iff]
  rw [ite_eq_right hq]
  refine sum_congr rfl fun h _ => ?_
  by_cases hd : d ∣ i+1 <;> by_cases hh : h ∣ i+1 <;>
    simp [abHit,hq,hd,hh,Nat.lcm_dvd_iff]
  ring

theorem avbInnerEq (q d : ℕ) :
    avbInner q d = ∑ h ∈ (6:ℕ).divisors, afJ (1/3) h *
      (avbProg q (Nat.lcm d h) - avbProg q (Nat.lcm (Nat.lcm d h) q)) := by
  unfold avbInner
  simp_rw [avbOneEq]
  rw [sum_comm]
  simp only [← mul_sum,sum_sub_distrib,avbProg]

/-- Every fixed divisor contributes a genuine limit, independent of the
residue of q. In this auxiliary sum q need not be prime. -/
theorem avbInnerLimit (hd : 0 < d) :
    Tendsto (fun q => avbInner q d) atTop (𝓝 (3 * avbA d / d)) := by
  have eq : 3 * avbA d / d =
      ∑ h ∈ (6:ℕ).divisors, afJ (1/3) h * (3 / (Nat.lcm d h:ℝ) - 0) := by
    rw [avbA,mul_sum,sum_div]
    refine sum_congr rfl fun h hh => ?_
    have := Nat.lcm_pos hd (Nat.pos_of_mem_divisors hh)
    rw [sub_zero]
    field_simp
  simp_rw [avbInnerEq,eq]
  refine tendsto_finsetSum _ fun h hh => ?_
  have pos := Nat.lcm_pos hd (Nat.pos_of_mem_divisors hh)
  exact ((avbProgLimit pos).sub (avbProgOmit pos)).const_mul _

#print axioms avbOneBound
#print axioms avbInnerBound
#print axioms avbInnerEq
#print axioms avbInnerLimit
end Pairing.Work.Growth
