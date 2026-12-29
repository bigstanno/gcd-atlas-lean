import AVBUInner

noncomputable section
namespace Pairing.Work.Growth
open Finset Board Filter
open scoped Topology
set_option maxHeartbeats 1800000
variable {q k d h m : ℕ}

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


private theorem avbuOne (hq : 0 < q) (hd : 0 < d) (i : ℕ) :
    avbOne q d i ≤ 6 / avbuD q d := by
  refine (avbOneCap q d i).trans ?_
  have np := avbNPos hq
  have dp := avbuDPos hq hd
  rw [abHit]
  split
  · rename_i hi
    rw [mul_one,avbWeight,← mul_div_assoc,mul_one]
    exact div_le_div_of_nonneg_left (by norm_num) dp (mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow (by positivity)
        (by exact_mod_cast Nat.le_of_dvd (Nat.succ_pos _) hi) (by norm_num)) np.le)
  · rw [mul_zero,mul_zero]
    positivity

def avbuL (d : ℕ) := afJ (1/3) d * (3 * avbA d / d)^2

theorem avbuLBound (d : ℕ) : avbuL d ≤ 324 * (1 / (d:ℝ)^(4/3:ℝ)) := by
  refine le_of_tendsto (avbTermLimit d) ((eventually_gt_atTop 0).mono fun q hq => ?_)
  exact (le_abs_self _).trans (avbTermBound hq d)

theorem avbuTerm (hd : 0 < d) (hdq : d ≤ 6*q-1) :
    avbuL d - avbTerm q d ≤ (4644 / avbN q) * (1 / (d:ℝ)) := by
  have hq : 0 < q := by omega
  have dp := avbuDPos hq hd
  have xp := avbNPos hq
  have cap : 3 * avbA d / d ≤ 18 / (d:ℝ) :=
    le_of_tendsto (avbInnerLimit hd) ((eventually_gt_atTop 0).mono fun _ h => avbInnerBound h hd)
  have nn : 0 ≤ 3 * avbA d / d :=
    ge_of_tendsto (avbInnerLimit hd) (Eventually.of_forall fun _ => avbInnerNN _ _)
  have b := avbInnerBound hq hd
  have p := avbInnerNN q d
  have sum : 3 * avbA d / d + avbInner q d ≤ 36 / (d:ℝ) := (add_le_add cap b).trans_eq (by ring)
  have sqc := mul_le_mul (avbuInner hd hdq) sum (add_nonneg nn p) (by positivity)
  have dia : (∑ i ∈ range (6*q-1), avbOne q d i ^ 2) ≤ (6 / avbuD q d)*(18 / (d:ℝ)) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left b (by positivity))
    rw [avbInner,mul_sum]
    exact sum_le_sum fun i _ => by
      rw [sq]
      exact mul_le_mul_of_nonneg_right (avbuOne hq hd i) (avbOneNN _ _ _)
  have r : (3 * avbA d / d)^2 - avbOff q d ≤
      (126 / avbuD q d)*(36 / (d:ℝ)) + (6 / avbuD q d)*(18 / (d:ℝ)) := by
    rw [avbOffEq]
    linarith only [sqc,dia]
  rw [avbuL,avbTerm,← mul_sub]
  refine (mul_le_mul_of_nonneg_left r
    (afJPos (by norm_num : (0:ℝ) < 1/3) hd).le).trans ?_
  refine (mul_le_mul_of_nonneg_right (avbJordanBound hd) (by positivity)).trans_eq ?_
  unfold avbuD
  field_simp
  ring

#print axioms avbuLBound
#print axioms avbuTerm
end Pairing.Work.Growth
