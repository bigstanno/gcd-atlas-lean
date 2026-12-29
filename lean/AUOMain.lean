import AUOCount
import AUOEdge
noncomputable section
namespace Pairing.Work.Growth
open Finset Board
set_option maxHeartbeats 3000000
variable {m n i j : ℕ} {a : ℝ}

private theorem auoMean (hm : 0 < m) :
    (∑ k ∈ acPairs m, aeW 1 k) ≤ 2*(m:ℝ) := by
  have h := Study03.mean_upper m
  rw [Study03.edges_eq, ← Study03.bridge, div_le_iff₀ (by positivity), ← aeSum] at h
  exact h

/-- After removing the two orientations of each doubling edge, the remaining
scaled mass decays geometrically, uniformly even when the graph grows. -/
theorem auoRemainder (hm : 0 < m) (ha : 2 ≤ a) :
    (∑ k ∈ acPairs m \ auoTop m, aeW a k * (2:ℝ)^a) ≤
      4*(m:ℝ)*((2:ℝ)/3)^(a-2) := by
  let t := ((2:ℝ)/3)^(a-2)
  have tp : 0 ≤ t := by unfold t; positivity
  have ub : (∑ k ∈ acPairs m \ auoTop m, aeW 1 k) ≤ 2*(m:ℝ) :=
    (sum_le_sum_of_subset_of_nonneg sdiff_subset
      (fun k _ _ => (Study03.kn _ _).le)).trans (auoMean hm)
  calc
    _ ≤ ∑ k ∈ acPairs m \ auoTop m, (2 * aeW 1 k) * t := by
      apply sum_le_sum
      intro k hk
      obtain ⟨h,nd⟩ := mem_sdiff.mp hk
      have ne : k.1.val ≠ k.2.val := fun e => (mem_filter.mp h).2 (Fin.ext e)
      have u := auoLight k.1 k.2 ne (fun d => nd (mem_filter.mpr ⟨h,d⟩))
      unfold aeW
      rw [Halves.power a]
      exact auoTail (Study03.kn _ _) u ha
    _ ≤ _ := by
      rw [← sum_mul,← mul_sum]
      exact mul_le_mul_of_nonneg_right (by linarith only [ub]) tp

theorem auoPrincipal (hn : 4 ≤ n) (even : Even n) (a : ℝ) :
    (∑ k ∈ auoTop (n-1), aeW a k * (2:ℝ)^a) = (n:ℝ)-2 := by
  calc
    _ = ∑ _k ∈ auoTop (n-1), (1:ℝ) := by
      apply sum_congr rfl
      intro k h
      have d := auoHeavy k.1 k.2 (mem_filter.mp h).2
      rw [aeW, Halves.power a,d,← Real.mul_rpow (by norm_num) (by norm_num)]
      norm_num
    _ = _ := by
      rw [sum_const,auoCount hn even,nsmul_eq_mul,mul_one,Nat.cast_sub (by omega : 2 ≤ n)]
      norm_num

/-- The sharper bound with coefficient six. -/
theorem auoSharp (hn : 4 ≤ n) (even : Even n) (ha : 2 ≤ a) :
    let u := ((∑ k ∈ acPairs (n-1), aeW a k) * (2:ℝ)^a) / ((n:ℝ)-2)
    1 ≤ u ∧ u ≤ 1 + 6 * ((2:ℝ)/3)^(a-2) := by
  have realn : (4:ℝ) ≤ n := by exact_mod_cast hn
  have np : 0 < (n:ℝ)-2 := by linarith
  have sub : auoTop (n-1) ⊆ acPairs (n-1) := filter_subset _ _
  have right := auoRemainder (show 0 < n-1 by omega) ha
  rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one] at right
  have left : 0 ≤ ∑ k ∈ acPairs (n-1) \ auoTop (n-1), aeW a k * (2:ℝ)^a := by
    apply sum_nonneg
    intro k _
    rw [aeW,Halves.power a]
    exact mul_nonneg (Real.rpow_nonneg (Study03.kn _ _).le _) (by positivity)
  dsimp only
  rw [sum_mul,← sum_sdiff sub,auoPrincipal hn even]
  constructor
  · rw [le_div_iff₀ np]
    linarith only [left]
  · rw [div_le_iff₀ np]
    have g := mul_le_mul_of_nonneg_right
      (show 4*((n:ℝ)-1) ≤ 6*((n:ℝ)-2) by linarith)
      (show 0 ≤ ((2:ℝ)/3)^(a-2) by positivity)
    linarith only [right,g]

theorem auOld (hn : 4 ≤ n) (even : Even n) (ha : 2 ≤ a) :
    let u := ((∑ k ∈ acPairs (n-1), aeW a k) * (2:ℝ)^a) / ((n:ℝ)-2)
    1 ≤ u ∧ u ≤ 1 + 1000 * ((2:ℝ)/3)^(a-2) := by
  obtain ⟨lo,hi⟩ := auoSharp hn even ha
  exact ⟨lo,hi.trans (by gcongr; norm_num)⟩

#print axioms auoRemainder
#print axioms auoPrincipal
#print axioms auoSharp
#print axioms auOld
end Pairing.Work.Growth
