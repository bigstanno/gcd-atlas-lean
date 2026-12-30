import AEScore

namespace PrimeEndpoint.Switch
noncomputable section
open Finset Real Set
set_option maxHeartbeats 2500000

/-- Ordered pair sum with its diagonal deleted, expanded as a square. -/
def X (j : ℕ) (a : ℝ) :=
  (∑ i ∈ range j, (((i:ℝ)+1)⁻¹)^a)^2 -
  ∑ i ∈ range j, (((i:ℝ)+1)⁻¹)^(2*a)

def B (a : ℝ) := 132 * ((2:ℝ)⁻¹)^(2*a) * X 6 (2*a) - X 12 a * X 6 a

private def low (i : ℕ) : ℝ :=
  (([10000,7071,5773,5000,4472,4082,3779,3535,3333,3162,3015,2886] : List ℕ).getD i 0 : ℝ) / 10000

private theorem lowBound (j : ℕ) (hj : j ≤ 12) :
    (∑ i ∈ range j, low i) ≤ ∑ i ∈ range j, (((i:ℝ)+1)⁻¹)^((1:ℝ)/2) := by
  refine sum_le_sum fun i hi => ?_
  have il := (mem_range.mp hi).trans_le hj
  rw [← sqrt_eq_rpow]
  refine (le_sqrt (by unfold low; positivity) (by positivity)).mpr ?_
  interval_cases i <;> norm_num [low,List.getD]

theorem signs : B (1/2) < 0 ∧ 0 < B 1 ∧ B 2 < 0 := by
  have hx (j : ℕ) (hj : j ≤ 12) :
      (∑ i ∈ range j, low i)^2 - (∑ i ∈ range j, ((i:ℝ)+1)⁻¹) ≤ X j (1/2) := by
    unfold X
    rw [show (2:ℝ)*(1/2) = 1 by norm_num]
    simp only [rpow_one]
    exact sub_le_sub (pow_le_pow_left₀ (sum_nonneg fun i _ => by unfold low; positivity) (lowBound j hj) 2) le_rfl
  have x6 : 107/10 < X 6 (1/2) := by
    apply lt_of_lt_of_le _ (hx 6 (by decide))
    norm_num [low,List.getD,sum_range_succ]
  have x12 : 28 < X 12 (1/2) := by
    apply lt_of_lt_of_le _ (hx 12 (by decide))
    norm_num [low,List.getD,sum_range_succ]
  refine ⟨?_,?_⟩
  · rw [B,sub_neg]
    apply lt_trans _ (mul_lt_mul_of_pos_left x6 (show 0 < (28:ℝ) by norm_num) |>.trans
      (mul_lt_mul_of_pos_right x12 (by linarith)))
    norm_num [X,sum_range_succ,rpow_ofNat]
  · norm_num [B,X,sum_range_succ,rpow_ofNat]

private theorem contX (j : ℕ) : Continuous (X j) := by
  unfold X
  fun_prop (disch := positivity)

theorem twoRoots :
    (∃ a ∈ Ioo (1/2:ℝ) 1, B a = 0) ∧ (∃ a ∈ Ioo (1:ℝ) 2, B a = 0) := by
  have c : Continuous B := by
    unfold B
    have c6 := contX 6
    have c12 := contX 12
    fun_prop (disch := positivity)
  obtain ⟨f,g,h⟩ := signs
  exact ⟨intermediate_value_Ioo (by norm_num : (1/2:ℝ) ≤ 1) c.continuousOn ⟨f,g⟩,
    intermediate_value_Ioo' (by norm_num : (1:ℝ) ≤ 2) c.continuousOn ⟨h,g⟩⟩

#print axioms signs
#print axioms twoRoots

/-- Full d=2 Jordan contribution at p=13. This is a summand, not the score. -/
def T (a : ℝ) := (1 - ((2:ℝ)⁻¹)^(2*a)) * B a

theorem twoSwitches : T (1/2) < 0 ∧ 0 < T 1 ∧ T 2 < 0 ∧
    (∃ a ∈ Ioo (1/2:ℝ) 1, T a = 0) ∧ (∃ a ∈ Ioo (1:ℝ) 2, T a = 0) := by
  obtain ⟨s,t,u⟩ := signs
  obtain ⟨⟨a,ha,ea⟩,⟨b,hb,eb⟩⟩ := twoRoots
  exact ⟨mul_neg_of_pos_of_neg (by norm_num [rpow_ofNat]) s,
    mul_pos (by norm_num [rpow_ofNat]) t,
    mul_neg_of_pos_of_neg (by norm_num [rpow_ofNat]) u,
    ⟨a,ha,by rw [T,ea,mul_zero]⟩,⟨b,hb,by rw [T,eb,mul_zero]⟩⟩

#print axioms twoSwitches
end
end PrimeEndpoint.Switch
