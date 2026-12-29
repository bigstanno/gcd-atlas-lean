import ATLLower
noncomputable section
namespace Pairing.Work.Growth
open Finset
set_option maxHeartbeats 2200000
variable {n m d q : ℕ} {a : ℝ}

/-- Truncated convolution. Each (d,k) contributes the divisor d of the label d*k. -/
theorem avlConv (n m : ℕ) (ha : 0 < a) (f : ℕ → ℝ) (fp : ∀ d, 0 ≤ f d) :
    ∑ d ∈ Icc 1 n, ∑ k ∈ Icc 1 m, afJ a d * f (d*k) ≤
    ∑ j ∈ Icc 1 (n*m), (j:ℝ)^(2*a) * f j := by
  let t := Icc 1 (n*m)
  let w := fun d j => if d ∣ j then afJ a d * f j else 0
  have pos (d j : ℕ) (hd : 0 < d) : 0 ≤ w d j := by
    unfold w
    split
    · exact mul_nonneg (afJPos ha hd).le (fp _)
    · exact le_rfl
  calc
    _ ≤ ∑ d ∈ Icc 1 n, ∑ j ∈ t, w d j := by
      refine sum_le_sum fun d hd => ?_
      obtain ⟨dp,du⟩ := mem_Icc.mp hd
      have sub : (Icc 1 m).image (d * ·) ⊆ t := by
        intro j hj
        obtain ⟨k,hk,rfl⟩ := mem_image.mp hj
        obtain ⟨kp,ku⟩ := mem_Icc.mp hk
        exact mem_Icc.mpr ⟨Nat.mul_pos dp kp,Nat.mul_le_mul du ku⟩
      refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (f:=w d) sub (fun j _ _ => pos d j dp))
      rw [sum_image (fun u _ v _ h => Nat.eq_of_mul_eq_mul_left dp h)]
      simp [w]
    _ ≤ _ := by
      rw [sum_comm]
      refine sum_le_sum fun j hj => ?_
      have jp : 0 < j := (mem_Icc.mp hj).1
      rw [← afJSum ha jp,sum_mul]
      unfold w
      rw [← sum_filter]
      refine sum_le_sum_of_subset_of_nonneg ?_ (fun d hd _ =>
        mul_nonneg (afJPos ha (Nat.pos_of_mem_divisors hd)).le (fp j))
      exact fun d hd => Nat.mem_divisors.mpr ⟨(mem_filter.mp hd).2,jp.ne'⟩

theorem avlSquareConv (n m : ℕ) (ha : 0 < a) :
    (∑ d ∈ Icc 1 n, afJ a d / (d:ℝ)^2) * (∑ k ∈ Icc 1 m, 1 / (k:ℝ)^2) ≤
    ∑ j ∈ Icc 1 (n*m), (j:ℝ)^(2*a) / (j:ℝ)^2 := by
  have h := avlConv n m ha (fun x => 1/(x:ℝ)^2) (fun _ => by positivity)
  rw [sum_mul]
  simpa only [Nat.cast_mul,mul_pow,mul_sum,div_eq_mul_inv,mul_one,one_mul,
    mul_inv,mul_assoc] using h

theorem avlHarmConv (hn : 1 ≤ n) (hm : 1 ≤ m) (ha : 0 < a) :
    (∑ d ∈ Icc 1 n, anRate d a / (d:ℝ)) * (∑ k ∈ Icc 1 m, 1 / ((k:ℝ)^(2*a)*k)) ≤
    1 + Real.log n + Real.log m := by
  have h := avlConv n m ha (fun x => 1/((x:ℝ)^(2*a)*x)) (fun _ => by positivity)
  refine le_trans ?_ (h.trans ?_)
  · rw [sum_mul]
    refine sum_le_sum fun d hd => ?_
    rw [mul_sum]
    refine sum_le_sum fun k hk => ?_
    have dp : 0 < d := (mem_Icc.mp hd).1
    have kp : 0 < k := (mem_Icc.mp hk).1
    rw [anRate,Nat.cast_mul,Real.mul_rpow (by positivity) (by positivity)]
    exact le_of_eq (by field_simp)
  · have hh := aoHarmonic (Nat.mul_pos hn hm)
    rw [Nat.cast_mul,Real.log_mul (by positivity) (by positivity),← add_assoc] at hh
    refine le_trans ?_ hh
    refine sum_le_sum fun j hj => ?_
    have jp : 0 < j := (mem_Icc.mp hj).1
    exact le_of_eq (by field_simp)

#print axioms avlConv
#print axioms avlSquareConv
#print axioms avlHarmConv
end Pairing.Work.Growth

