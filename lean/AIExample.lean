import AIExampleBound

noncomputable section
namespace Pairing.Work.Growth
open Finset Board
set_option maxRecDepth 16000
set_option maxHeartbeats 2500000

/-- Both orientations of four old-label pairs. The Fin indices start at zero. -/
private def aiEight : Finset (Fin 101 × Fin 101) :=
  {(16,33),(33,16),(16,50),(50,16),(33,50),(50,33),(33,67),(67,33)}

private theorem aiKernel (i j : ℕ) :
    Arrival.kernel 1 i j = (aaDen i j : ℝ)⁻¹ := by
  have dv : (Nat.gcd (i+1) (j+1))^2 ∣ (i+1)*(j+1) := by
    rw [sq]
    exact Nat.mul_dvd_mul (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right _ _)
  have eq : (aaDen i j : ℝ) * (Nat.gcd (i+1) (j+1) : ℝ)^2 =
      (↑(i+1 : ℕ) : ℝ) * ↑(j+1 : ℕ) := by
    exact_mod_cast Nat.div_mul_cancel dv
  have pos := Nat.gcd_pos_of_pos_left (j+1) (Nat.succ_pos i)
  rw [Study03.kernelValue,← Arrival.castSize,← Arrival.castSize,← eq,
    mul_comm (aaDen i j : ℝ),← div_div,div_self (by positivity),one_div]

private theorem aiWitness (k : Fin 101 × Fin 101) (hk : k ∈ aiEight) :
    1/36 ≤ ahShared 102 (15/16) k * aeV (15/16) k := by
  have all : ∀ j ∈ aiEight, Nat.gcd (j.1.val+1) (j.2.val+1) ∣ 102 ∧
      acDen 101 j.1 j.2 j.1 j.2 = 36 := by decide +kernel
  obtain ⟨dvd,den⟩ := all k hk
  have eq : Arrival.kernel 1 k.1 k.2 * (Arrival.kernel 1 k.1 101 * Arrival.kernel 1 k.2 101)
      = 1/36 := by
    have c : (acDen 101 k.1 k.2 k.1 k.2:ℝ) = 36 := by exact_mod_cast den
    unfold acDen at c
    rw [aiKernel,aiKernel,aiKernel,← mul_inv,← mul_inv,← Nat.cast_mul,← Nat.cast_mul,c,one_div]
  rw [(ahSharedEq (n:=102) (a:=15/16) (by norm_num) k).mpr dvd]
  simp only [aeW,aeV,Halves.power (15/16)]
  rw [← Real.mul_rpow (Study03.kn k.1 101).le (Study03.kn k.2 101).le,
    ← Real.mul_rpow (Study03.kn k.1 k.2).le
      (mul_pos (Study03.kn k.1 101) (Study03.kn k.2 101)).le,eq]
  exact (Real.rpow_one _).symm.le.trans (Real.rpow_le_rpow_of_exponent_ge
    (by norm_num) (by norm_num) (by norm_num))

theorem aiSharedLower :
    2/9 ≤ ∑ k ∈ acPairs 101, ahShared 102 (15/16) k * aeV (15/16) k := by
  have sub : aiEight ⊆ acPairs 101 := by
    intro k hk
    have ne : ∀ j ∈ aiEight, j.1 ≠ j.2 := by decide +kernel
    exact mem_filter.mpr ⟨mem_univ _,ne k hk⟩
  have c : aiEight.card = 8 := by decide +kernel
  calc
    _ = ∑ _k ∈ aiEight, (1:ℝ)/36 := by rw [sum_const,c,nsmul_eq_mul]; norm_num
    _ ≤ ∑ k ∈ aiEight, ahShared 102 (15/16) k * aeV (15/16) k :=
      sum_le_sum aiWitness
    _ ≤ _ := by
      apply sum_le_sum_of_subset_of_nonneg sub
      intro k _ _
      have sp := mul_pos (Arrival.sizePos k.1) (Arrival.sizePos k.2)
      apply mul_nonneg
      · unfold ahShared
        positivity
      · exact (mul_pos (ahHighKernelPos _ _ _) (ahHighKernelPos _ _ _)).le

attribute [local irreducible] ahDom nScore acPairs aeV aeW ahShared

/-- The full proper-divisor block succeeds at the same exponent where its
one-term and two-term subblocks fail. -/
theorem aiExample :
    ahDom 102 (15/16) (ahInside 102) ∧ 1 < nScore (15/16) 102 := by
  have dom : ahDom 102 (15/16) (ahInside 102) := by
    refine ahTransfer (n:=102) (a:=15/16) (by decide) (by norm_num) ?_
    change 2*(∑ k ∈ acPairs 101, aeW (15/16) k)*ahMu < _
    have t := mul_le_mul aiEdgeUpper aiMeanUpper
      (by linarith only [ahMeanFloor]) (by norm_num)
    exact lt_of_lt_of_le (by linarith only [t]) aiSharedLower
  exact ⟨dom,ahToScore (n:=102) (a:=15/16) (K:=ahInside 102) (by decide) (by norm_num)
    (filter_subset _ _) dom⟩

#print axioms aiSharedLower
#print axioms aiExample
end Pairing.Work.Growth
