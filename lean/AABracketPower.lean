import AABracket
noncomputable section
namespace Pairing.Work.Growth
open Study03 Board
set_option maxHeartbeats 3600000
set_option maxRecDepth 15000

private theorem abDenDvd (i j : ℕ) : (Nat.gcd (i+1) (j+1))^2 ∣ (i+1)*(j+1) := by
  rw [sq]
  exact Nat.mul_dvd_mul (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right _ _)

private theorem abDenPos (i j : ℕ) : 0 < aaDen i j := by
  have pos := Nat.gcd_pos_of_pos_left (j+1) (Nat.succ_pos i)
  exact Nat.div_pos (Nat.le_of_dvd (by positivity) (abDenDvd i j)) (by positivity)

private theorem abKernel (i j : ℕ) :
    Arrival.kernel 1 i j = (aaDen i j : ℝ)⁻¹ := by
  have eq : (aaDen i j : ℝ) * (Nat.gcd (i+1) (j+1) : ℝ)^2 =
      (↑(i+1 : ℕ) : ℝ) * ↑(j+1 : ℕ) := by
    exact_mod_cast Nat.div_mul_cancel (abDenDvd i j)
  have pos := Nat.gcd_pos_of_pos_left (j+1) (Nat.succ_pos i)
  rw [Study03.kernelValue,← Arrival.castSize,← Arrival.castSize,← eq,
    mul_comm (aaDen i j : ℝ),← div_div,div_self (by positivity),one_div]


/-- A candidate table of twelve-place lower bounds, packed in radix 10^13.
The table generator is outside the trusted proof. Each entry is rechecked
after raising both sides to r and clearing the denominator. -/
private def abDigit (C d : ℕ) := C / (10000000000000^d) % 10000000000000

def abRow (C k r d : ℕ) : Bool :=
  let y := abDigit C d
  Nat.ble (y^r*d^k) (Study03.B^r) && Nat.ble (Study03.B^r) ((y+1)^r*d^k)

def abRows (C k r : ℕ) : Bool :=
  (List.range 306).all fun i => abRow C k r (i+1)

def abWeight (C : ℕ) (u : Bool) (i j : ℕ) :=
  let d := aaDen i j
  if d ≤ 306 then abDigit C d + u.toNat else Study03.B*u.toNat

private theorem abKernelPower (C k r : ℕ) (hr : 0 < r) (rows : abRows C k r = true)
    (i j : ℕ) : between (abWeight C false i j) (abWeight C true i j)
      ((Study03.B:ℝ) * Arrival.kernel ((k:ℝ)/r) i j) := by
  let d := aaDen i j
  have hd : 0 < d := abDenPos i j
  have pos : 0 < (d:ℝ) := by positivity
  have pp : (0:ℝ) < Study03.B := by norm_num [Study03.B]
  let Y := (Study03.B:ℝ) * (d:ℝ)⁻¹ ^ ((k:ℝ)/r)
  have yp : 0 < Y := by unfold Y; positivity
  have eq : Y^r * (d:ℝ)^k = (Study03.B:ℝ)^r := by
    unfold Y
    rw [mul_pow,← Real.rpow_mul_natCast (by positivity),div_mul_cancel₀ _ (by positivity : (r:ℝ) ≠ 0),
      Real.rpow_natCast,inv_pow,mul_assoc,inv_mul_cancel₀ (by positivity),mul_one]
  rw [Halves.power,abKernel]
  change between (abWeight C false i j) (abWeight C true i j) Y
  by_cases small : d ≤ 306
  · have raw := List.all_eq_true.mp rows (d-1) (List.mem_range.mpr (by omega))
    rw [Nat.sub_add_cancel hd] at raw
    simp only [abRow,Bool.and_eq_true,Nat.ble_eq] at raw
    change between (if d ≤ 306 then abDigit C d + (false:Bool).toNat else _)
      (if d ≤ 306 then abDigit C d + (true:Bool).toNat else _) Y
    simp only [between,ite_eq_left small,Bool.toNat_false,Bool.toNat_true,Nat.add_zero]
    constructor
    · apply (pow_le_pow_iff_left₀ (Nat.cast_nonneg _) yp.le hr.ne').mp
      apply (mul_le_mul_iff_left₀ (pow_pos pos k)).mp
      rw [eq]
      exact_mod_cast raw.1
    · apply (pow_le_pow_iff_left₀ yp.le (Nat.cast_nonneg _) hr.ne').mp
      apply (mul_le_mul_iff_left₀ (pow_pos pos k)).mp
      rw [eq]
      exact_mod_cast raw.2
  · have large : ¬aaDen i j ≤ 306 := small
    simp only [abWeight,ite_eq_right large,Bool.toNat_false,Bool.toNat_true,mul_zero,mul_one,between,Nat.cast_zero]
    refine ⟨yp.le,?_⟩
    apply (pow_le_pow_iff_left₀ yp.le pp.le hr.ne').mp
    apply (mul_le_mul_iff_left₀ (pow_pos pos k)).mp
    rw [eq]
    exact le_mul_of_one_le_right (by positivity) (one_le_pow₀ (by exact_mod_cast hd))

theorem abRationalScore (C k r d : ℕ) (hr : 0 < r) (rows : abRows C k r = true)
    (ok : aaVerify18 (abWeight C) d = true) :
    (d:ℝ) < 1000*nScore ((k:ℝ)/r) 18 ∧ 1000*nScore ((k:ℝ)/r) 18 < (d:ℝ)+1 :=
  aaVerified18 _ _ _ (by norm_num [Study03.B] : 0 < (Study03.B:ℝ))
    (abKernelPower C k r hr rows) d ok

#print axioms abRationalScore
end Pairing.Work.Growth
