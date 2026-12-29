import AFFinal
noncomputable section
namespace Pairing.Work.Growth

/-- Clear the denominator and compare sixteenth powers to check both rounding bounds. -/
theorem ahRoot {x b : ℕ} (h : 0 < b) (l : x^16*b^15 ≤ 1000000000000^16)
    (u : 1000000000000^16 ≤ (x+1)^16*b^15) :
    (x:ℝ) ≤ 1000000000000 * ((b:ℝ)⁻¹) ^ (15/16:ℝ) ∧
    1000000000000 * ((b:ℝ)⁻¹) ^ (15/16:ℝ) ≤ (x:ℝ)+1 := by
  let y := (1000000000000:ℝ) * ((b:ℝ)⁻¹) ^ (15/16:ℝ)
  have py : 0 < y := by unfold y; positivity
  have pb : 0 < (b:ℝ) := by positivity
  have eq : y^16 * (b:ℝ)^15 = (1000000000000:ℝ)^16 := by
    unfold y
    rw [mul_pow, ← Real.rpow_mul_natCast (by positivity),
      show (15/16:ℝ) * (↑(16:ℕ):ℝ) = (↑(15:ℕ):ℝ) by norm_num,
      Real.rpow_natCast, inv_pow, mul_assoc, inv_mul_cancel₀ (by positivity), mul_one]
  constructor
  · apply (pow_le_pow_iff_left₀ (Nat.cast_nonneg _) py.le (by decide : (16:ℕ) ≠ 0)).mp
    apply (mul_le_mul_iff_left₀ (pow_pos pb 15)).mp
    rw [eq]
    exact_mod_cast l
  · apply (pow_le_pow_iff_left₀ py.le (by positivity : 0 ≤ (x:ℝ)+1) (by decide : (16:ℕ) ≠ 0)).mp
    apply (mul_le_mul_iff_left₀ (pow_pos pb 15)).mp
    rw [eq]
    exact_mod_cast u

theorem ahDenPos (i : ℕ) : 0 < aaDen i 101 :=
  Nat.pos_of_mul_pos_right (acDenPos 101 i 101 i i)

#print axioms ahRoot
#print axioms ahDenPos
end Pairing.Work.Growth
