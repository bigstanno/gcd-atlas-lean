import AEScore
noncomputable section
namespace Pairing.Work.Growth
open Finset Board
set_option maxHeartbeats 3000000
variable {m n i j : ℕ} {a : ℝ}

private theorem auoDouble {i j : ℕ} (h : j+1 = 2*(i+1)) :
    Arrival.kernel 1 i j = 1/2 := by
  rw [Study03.kernelValue,← Arrival.castSize,← Arrival.castSize,h,
    Nat.gcd_eq_left (dvd_mul_left _ _)]
  push_cast
  field_simp

theorem auoHeavy (i j : ℕ) (h : j+1 = 2*(i+1) ∨ i+1 = 2*(j+1)) :
    Arrival.kernel 1 i j = 1/2 := by
  rcases h with h|h
  · exact auoDouble h
  rw [← auoDouble h,Study03.kernelValue,Study03.kernelValue,Nat.gcd_comm,mul_comm (Arrival.size i)]

/-- If the labels are distinct and neither doubles the other then
the product of the two reduced labels is at least three. -/
theorem auoLight (i j : ℕ) (ne : i ≠ j)
    (h : ¬ (j+1 = 2*(i+1) ∨ i+1 = 2*(j+1))) :
    Arrival.kernel 1 i j ≤ 1/3 := by
  let g := Nat.gcd (i+1) (j+1)
  have gp : 0 < g := Nat.gcd_pos_of_pos_left _ (by omega)
  obtain ⟨x,hx⟩ := (show g ∣ i+1 from Nat.gcd_dvd_left _ _)
  obtain ⟨y,hy⟩ := (show g ∣ j+1 from Nat.gcd_dvd_right _ _)
  have xp : 1 ≤ x := by by_contra! e; rw [show x=0 by omega,mul_zero] at hx; omega
  have yp : 1 ≤ y := by by_contra! e; rw [show y=0 by omega,mul_zero] at hy; omega
  have d : 3 ≤ x*y := by
    by_contra! t
    have xs : x ≤ 2 := by have := Nat.le_mul_of_pos_right x yp; omega
    have ys : y ≤ 2 := by have := Nat.le_mul_of_pos_left y xp; omega
    interval_cases x <;> interval_cases y <;> simp only [mul_one,mul_two] at hx hy <;> omega
  have bound : 3 * g^2 ≤ (i+1)*(j+1) := by
    rw [hx,hy]
    calc
      _ ≤ (x*y)*g^2 := Nat.mul_le_mul_right _ d
      _ = _ := by ring
  rw [Study03.kernelValue,← Arrival.castSize,← Arrival.castSize,
      div_le_div_iff₀ (by positivity) (by norm_num),one_mul,mul_comm]
  exact_mod_cast bound

/-- At any exponent at least two, the scaled contribution on a light pair
is bounded by the exponent-one mass times a common vanishing factor. -/
theorem auoTail {w : ℝ} (wp : 0 < w) (ws : w ≤ 1/3) (ha : 2 ≤ a) :
    w^a * (2:ℝ)^a ≤ (2*w) * ((2:ℝ)/3)^(a-2) := by
  have h : w*2 ≤ 2/3 := by linarith
  have w2 : 0 < w*2 := by positivity
  rw [← Real.mul_rpow wp.le (by norm_num),show a = 1 + (a-1) by ring,
      Real.rpow_add w2,Real.rpow_one]
  rw [show 1+(a-1)-2 = a-2 by ring, mul_comm w 2]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have s : 2*w ≤ 2/3 := by linarith
  exact (Real.rpow_le_rpow (by positivity) s (by linarith : 0 ≤ a-1)).trans
    (Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) (by linarith))

#print axioms auoHeavy
#print axioms auoLight
#print axioms auoTail
end Pairing.Work.Growth
