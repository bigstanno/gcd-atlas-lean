import ATEscape
noncomputable section
namespace Pairing.Work.Growth
open Finset Board Filter
open scoped Topology
set_option maxHeartbeats 3000000
variable {m n p q : ℕ} {a : ℝ}

/-- Extract a leading multiplicity without paying the growing number of
terms. The single moment at exponent one pays for the entire remainder. -/
theorem auRemainder {ι : Type} (s : Finset ι) (d : ι → ℕ) (w : ℝ → ι → ℝ)
    (D : ℕ) (pos : 0 < D) (base : ∀ i ∈ s, D ≤ d i)
    (h : ∀ b i, w b i = ((d i : ℝ)⁻¹)^b)
    (mass : ∑ i ∈ s, w 1 i ≤ 256) (ha : 1 ≤ a) :
    let c := ((s.filter (fun i => d i = D)).card:ℝ)
    let z := (∑ i ∈ s, w a i) * (D:ℝ)^a
    c ≤ z ∧ z ≤ c + 256 * D * ((D:ℝ)/(D+1))^(a-1) := by
  intro c z
  let r := ((D:ℝ)/(D+1))^(a-1)
  let t := s.filter (fun i => ¬ d i = D)
  have nn : 0 ≤ r := by unfold r; positivity
  have calcW (i : ι) : w a i * (D:ℝ)^a = ((D:ℝ)/(d i))^a := by
    rw [h,← Real.mul_rpow (by positivity) (by positivity),mul_comm,← div_eq_mul_inv]
  have main : z = c + ∑ i ∈ t, w a i * (D:ℝ)^a := by
    unfold z c t
    rw [sum_mul,← sum_filter_add_sum_filter_not s (fun i => d i = D)]
    congr 1
    rw [← mul_one (((s.filter (fun i => d i = D)).card):ℝ),← nsmul_eq_mul,← sum_const]
    refine sum_congr rfl fun i hi => ?_
    rw [calcW,(mem_filter.mp hi).2,div_self (by positivity),Real.one_rpow]
  rw [main]
  refine ⟨le_add_of_nonneg_right (sum_nonneg fun i _ => by rw [calcW]; positivity),
    add_le_add_right ?_ _⟩
  calc
    _ ≤ ∑ i ∈ t, w 1 i * D * r := by
      refine sum_le_sum fun i hi => ?_
      obtain ⟨hi,he⟩ := mem_filter.mp hi
      have l : (D:ℝ)+1 ≤ d i := by exact_mod_cast (show D+1 ≤ d i from
        Nat.succ_le_of_lt (lt_of_le_of_ne (base i hi) (Ne.symm he)))
      rw [calcW,h,Real.rpow_one,mul_comm _ (D:ℝ),← div_eq_mul_inv]
      have e := Real.rpow_add (show 0 < (D:ℝ)/d i by
        have : 0 < (d i:ℝ) := by linarith
        positivity) (1:ℝ) (a-1)
      rw [show 1+(a-1)=a by ring,Real.rpow_one] at e
      rw [e]
      exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity)
        (div_le_div_of_nonneg_left (by positivity) (by positivity) l)
        (sub_nonneg.mpr ha)) (by positivity)
    _ ≤ _ := by
      rw [← sum_mul,← sum_mul]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        ((sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun i _ _ => by
          rw [h]; positivity)).trans mass) (by positivity)) nn

#print axioms auRemainder

end Pairing.Work.Growth
