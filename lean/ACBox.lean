import ABMinimum

noncomputable section
namespace Pairing.Work.Growth
set_option maxHeartbeats 1200000
set_option maxRecDepth 12000

/-- Forward difference of the integer squared hinge. -/
def acSlopeI (i k : ℕ) : ℤ :=
  (((i+1-k : ℕ)^2 : ℕ) : ℤ) - (((i-k : ℕ)^2 : ℕ) : ℤ)

/-- The complementary hinge uses the final slope at bin 200. -/
def acRevI (i k : ℕ) : ℤ :=
  acSlopeI i k + 2*(200-(i:ℤ)) - acSlopeI 200 k

theorem acSlopeCast (i k : ℕ) :
    (acSlopeI i k : ℝ) = max (2*(i:ℝ)+1-2*k) 0 := by
  unfold acSlopeI
  rcases le_or_gt k i with le | gt
  · have r : (k:ℝ) ≤ i := by exact_mod_cast le
    rw [max_eq_left (by linarith only [r] : 0 ≤ 2*(i:ℝ)+1-2*k)]
    push_cast [Nat.cast_sub le, Nat.cast_sub (show k ≤ i+1 by omega)]
    ring
  · have r : (i:ℝ)+1 ≤ k := by exact_mod_cast (show i+1 ≤ k from gt)
    rw [Nat.sub_eq_zero_of_le gt, Nat.sub_eq_zero_of_le gt.le,
      max_eq_right (by linarith only [r] : 2*(i:ℝ)+1-2*k ≤ 0)]
    norm_num

theorem acRevCast (i k : ℕ) (hk : k ≤ 200) :
    (acRevI i k : ℝ) = max (2*(k:ℝ)-1-2*i) 0 := by
  have r : (k:ℝ) ≤ 200 := by exact_mod_cast hk
  unfold acRevI
  rw [Int.cast_sub, Int.cast_add, acSlopeCast, acSlopeCast]
  push_cast
  rw [max_eq_left (by linarith only [r] : 0 ≤ 2*(200:ℝ)+1-2*k)]
  by_cases le : 0 ≤ 2*(i:ℝ)+1-2*k
  · rw [max_eq_left le, max_eq_right (by linarith : 2*(k:ℝ)-1-2*i ≤ 0)]
    ring
  · rw [max_eq_right (le_of_not_ge le), max_eq_left (by linarith : 0 ≤ 2*(k:ℝ)-1-2*i)]
    ring

theorem acBinBox {i d : ℕ} {x : ℝ} (hi : 2 ≤ i) (hd : 0 < d)
    (cut : d ≤ 19476288) (lo : (i:ℝ)*aaStep ≤ x) (up : x ≤ ((i:ℝ)+1)*aaStep) :
    let k := (d^8).log2
    ((acSlopeI (i-2) k:ℝ)*aaStep ≤ 2*max (x-Real.log d) 0 ∧
        2*max (x-Real.log d) 0 ≤ (acSlopeI (i+1) k:ℝ)*aaStep) ∧
      ((acRevI (i+1) k:ℝ)*aaStep ≤ 2*max (Real.log d-x) 0 ∧
        2*max (Real.log d-x) 0 ≤ (acRevI (i-2) k:ℝ)*aaStep) := by
  have hk : (d^8).log2 ≤ 200 := by
    by_contra! hn
    have a := Nat.log2_self_le (show d^8 ≠ 0 by positivity)
    have b : (2:ℕ)^201 ≤ 2^(d^8).log2 := Nat.pow_le_pow_right (by decide) hn
    have c : (19476288:ℕ)^8 < 2^201 := by decide +kernel
    exact c.not_ge (b.trans (a.trans (Nat.pow_le_pow_left cut 8)))
  obtain ⟨low,high⟩ := aaLogBox hd
  dsimp only
  rw [acSlopeCast, acSlopeCast, acRevCast _ _ hk, acRevCast _ _ hk,
    Nat.cast_sub hi, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat]
  simp only [max_mul_of_nonneg _ _ aaStepPos.le,
    mul_max_of_nonneg _ _ (show (0:ℝ) ≤ 2 by norm_num), zero_mul, mul_zero]
  constructor <;> constructor <;> apply max_le_max _ le_rfl <;>
    linarith only [low, high, lo, up, aaStepPos]

#print axioms acSlopeCast
#print axioms acRevCast
#print axioms acBinBox
end Pairing.Work.Growth

