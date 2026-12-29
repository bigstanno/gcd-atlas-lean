import ACLog

noncomputable section
namespace Pairing.Work.Growth
set_option maxHeartbeats 1000000

private theorem acSqDvd (i j : ℕ) : (Nat.gcd (i+1) (j+1))^2 ∣ (i+1)*(j+1) := by
  rw [sq]
  exact Nat.mul_dvd_mul (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right _ _)

private theorem acSqKernel (i j : ℕ) :
    Arrival.kernel 1 i j = (aaDen i j : ℝ)⁻¹ := by
  have eq : (aaDen i j : ℝ) * (Nat.gcd (i+1) (j+1) : ℝ)^2 =
      (↑(i+1 : ℕ) : ℝ) * ↑(j+1 : ℕ) := by
    exact_mod_cast Nat.div_mul_cancel (acSqDvd i j)
  have pos := Nat.gcd_pos_of_pos_left (j+1) (Nat.succ_pos i)
  rw [Study03.kernelValue,← Arrival.castSize,← Arrival.castSize,← eq,
    mul_comm (aaDen i j : ℝ),← div_div,div_self (by positivity),one_div]

theorem acAtomPair {m : ℕ} (i j k l : Fin m) :
    -Real.log (aaAtom i j k l) = Real.log (acDen m i j k l : ℝ) := by
  rw [aaAtom, acSqKernel, acSqKernel, acSqKernel, acDen]
  simp only [Nat.cast_mul, ← mul_inv, Real.log_inv, neg_neg]

/-- The observed triangle has two incidences at each label. Its root
is the product of labels divided by the three pairwise gcds. -/
def acRoot (m i j : ℕ) : ℕ :=
  ((i+1)*(j+1)*(m+1)) /
    (Nat.gcd (i+1) (j+1) * (Nat.gcd (i+1) (m+1) * Nat.gcd (j+1) (m+1)))

theorem acSquareExact (m i j : ℕ) : acDen m i j i j = (acRoot m i j)^2 := by
  let g := Nat.gcd (i+1) (j+1) * (Nat.gcd (i+1) (m+1) * Nat.gcd (j+1) (m+1))
  let t := (i+1)*(j+1)*(m+1)
  have gp : 0 < g := Nat.mul_pos (Nat.gcd_pos_of_pos_left _ (Nat.succ_pos _))
    (Nat.mul_pos (Nat.gcd_pos_of_pos_left _ (Nat.succ_pos _))
      (Nat.gcd_pos_of_pos_left _ (Nat.succ_pos _)))
  have step (a b : ℕ) : aaDen a b * (Nat.gcd (a+1) (b+1))^2 = (a+1)*(b+1) :=
    Nat.div_mul_cancel (acSqDvd a b)
  have eq : acDen m i j i j * g^2 = t^2 := by
    unfold acDen g t
    rw [mul_pow, mul_pow (Nat.gcd (i+1) (m+1)), mul_mul_mul_comm (aaDen i j),
      mul_mul_mul_comm (aaDen i m), step, step, step]
    ring
  have dvd : g ∣ t := (Nat.pow_dvd_pow_iff two_ne_zero).mp
    (show g^2 ∣ t^2 from ⟨acDen m i j i j, eq.symm.trans (mul_comm _ _)⟩)
  apply Nat.eq_of_mul_eq_mul_right (pow_pos gp 2)
  change acDen m i j i j * g^2 = (t / g)^2 * g^2
  rw [eq, ← mul_pow, Nat.div_mul_cancel dvd]

theorem acSquare (m i j : ℕ) : ∃ s : ℕ, acDen m i j i j = s^2 :=
  ⟨acRoot m i j, acSquareExact m i j⟩

#print axioms acAtomPair
#print axioms acSquareExact
#print axioms acSquare
end Pairing.Work.Growth
