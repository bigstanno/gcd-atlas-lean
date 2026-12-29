import ACBins
noncomputable section
namespace Pairing.Work.Growth
open Finset ArithmeticFunction
open scoped ArithmeticFunction
set_option maxHeartbeats 2200000
set_option maxRecDepth 12000
variable {m : ℕ}

set_option maxHeartbeats 6200000
set_option maxRecDepth 32000
attribute [local irreducible] aaG

private theorem acPart0 : (List.range 23).all (fun i => acPass (50+i)) = true := by decide +kernel
private theorem acPart1 : (List.range 23).all (fun i => acPass (73+i)) = true := by decide +kernel
private theorem acPart2 : (List.range 23).all (fun i => acPass (96+i)) = true := by decide +kernel
private theorem acPart3 : (List.range 23).all (fun i => acPass (119+i)) = true := by decide +kernel
private theorem acPart4 : (List.range 23).all (fun i => acPass (142+i)) = true := by decide +kernel
private theorem acPart5 : (List.range 23).all (fun i => acPass (165+i)) = true := by decide +kernel

theorem acGridPass {i : ℕ} (hl : 50 ≤ i) (hu : i < 188) : acPass i = true := by
  have cases : i < 73 ∨ 73 ≤ i ∧ i < 96 ∨ 96 ≤ i ∧ i < 119 ∨ 119 ≤ i ∧ i < 142 ∨
      142 ≤ i ∧ i < 165 ∨ 165 ≤ i := by omega
  rcases cases with h|h|h|h|h|h
  · have h := List.all_eq_true.mp acPart0 (i-50) (List.mem_range.mpr (by omega))
    rwa [show 50+(i-50) = i by omega] at h
  · have h := List.all_eq_true.mp acPart1 (i-73) (List.mem_range.mpr (by omega))
    rwa [show 73+(i-73) = i by omega] at h
  · have h := List.all_eq_true.mp acPart2 (i-96) (List.mem_range.mpr (by omega))
    rwa [show 96+(i-96) = i by omega] at h
  · have h := List.all_eq_true.mp acPart3 (i-119) (List.mem_range.mpr (by omega))
    rwa [show 119+(i-119) = i by omega] at h
  · have h := List.all_eq_true.mp acPart4 (i-142) (List.mem_range.mpr (by omega))
    rwa [show 142+(i-142) = i by omega] at h
  · have h := List.all_eq_true.mp acPart5 (i-165) (List.mem_range.mpr (by omega))
    rwa [show 165+(i-165) = i by omega] at h

theorem acBand18 {x : ℝ} (hx : 50*aaStep ≤ x) (hy : x ≤ 188*aaStep) : 0 < aaG 17 x := by
  let i := min 187 ⌊x/aaStep⌋₊
  have lb : 50 ≤ ⌊x/aaStep⌋₊ := Nat.le_floor (by
    rw [le_div_iff₀ aaStepPos]; norm_num; exact hx)
  have il : 50 ≤ i := le_min (by decide) lb
  have iu : i < 188 := lt_of_le_of_lt (min_le_left _ _) (by decide)
  have nx : 0 ≤ x := (mul_nonneg (by norm_num) aaStepPos.le).trans hx
  have h1 : (i:ℝ)*aaStep ≤ x := by
    rw [← le_div_iff₀ aaStepPos]
    exact (Nat.cast_le.mpr (min_le_right _ _)).trans (Nat.floor_le (div_nonneg nx aaStepPos.le))
  have h2 : x ≤ ((i:ℝ)+1)*aaStep := by
    rcases le_total 187 ⌊x/aaStep⌋₊ with a|a
    · unfold i; rw [min_eq_left a]; norm_num; exact hy
    · unfold i; rw [min_eq_right a, ← div_le_iff₀ aaStepPos]
      exact (Nat.lt_floor_add_one _).le
  exact acInterval (by omega) h1 h2 (acGridPass il iu)

#print axioms acGridPass
#print axioms acBand18
end Pairing.Work.Growth
