import AVMain
import AVSEscape
import ATDecay
noncomputable section
namespace Pairing.Work.Growth
open Finset Board Filter
open scoped Topology
set_option maxHeartbeats 3000000
variable {m n p q : ℕ} {a : ℝ}


private def avxD (k : Fin 5 × Fin 5) := acDen 5 k.1 k.2 k.1 k.2

/-- Histogram of all twenty ordered pairs. -/
theorem avxSix (a : ℝ) : atObs 6 a =
    8*((36:ℝ)⁻¹)^a + 4*((144:ℝ)⁻¹)^a + 6*((900:ℝ)⁻¹)^a + 2*((3600:ℝ)⁻¹)^a := by
  have cover : ∀ k ∈ acPairs 5, avxD k ∈ ({36,144,900,3600} : Finset ℕ) := by decide +kernel
  let D := ({36,144,900,3600} : Finset ℕ)
  let F := fun d : ℕ => ((d:ℝ)⁻¹)^a
  have t := sum_fiberwise_of_maps_to' (s:=acPairs 5) (g:=avxD) (t:=D) cover F
  change (∑ k ∈ acPairs 5, aeW a k * aeV a k) = _
  simp only [auObsDen]
  change (∑ k ∈ acPairs 5, F (avxD k)) = _
  rw [← t]
  simp only [sum_const,nsmul_eq_mul]
  unfold D
  rw [sum_insert (by decide),sum_insert (by decide),sum_insert (by decide),sum_singleton]
  rw [show ((acPairs 5).filter (fun k => avxD k = 36)).card = 8 by decide +kernel,
      show ((acPairs 5).filter (fun k => avxD k = 144)).card = 4 by decide +kernel,
      show ((acPairs 5).filter (fun k => avxD k = 900)).card = 6 by decide +kernel,
      show ((acPairs 5).filter (fun k => avxD k = 3600)).card = 2 by decide +kernel]
  unfold F
  push_cast
  ring

theorem avxHalf : atObs 6 (1/2) = 19/10 := by
  rw [avxSix]
  simp only [← Real.sqrt_eq_rpow,Real.sqrt_inv]
  norm_num [show Real.sqrt 36 = 6 by rw [show (36:ℝ)=6^2 by norm_num, Real.sqrt_sq (by norm_num)],
    show Real.sqrt 144 = 12 by rw [show (144:ℝ)=12^2 by norm_num, Real.sqrt_sq (by norm_num)],show Real.sqrt 900 = 30 by rw [show (900:ℝ)=30^2 by norm_num, Real.sqrt_sq (by norm_num)],
    show Real.sqrt 3600 = 60 by rw [show (3600:ℝ)=60^2 by norm_num, Real.sqrt_sq (by norm_num)]]

theorem avxFloor (hi : a ≤ 1/2) : 19/10 ≤ atObs 6 a := by
  rw [← avxHalf,avxSix,avxSix]
  repeat' apply add_le_add
  all_goals exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) hi) (by norm_num)

#print axioms avxSix
#print axioms avxHalf
#print axioms avxFloor

end Pairing.Work.Growth
