import AIExample
import AKCert
noncomputable section
namespace Pairing.Work.Growth
open Finset
set_option maxRecDepth 18000
set_option maxHeartbeats 2400000
private theorem akIncNonneg {m : ℕ} (a : ℝ) (k : Fin m × Fin m) :
    0 ≤ aeV a k := by
  rw [aeV, Halves.power a, Halves.power a]
  exact mul_nonneg (Real.rpow_nonneg (Study03.kn k.1 m).le _)
    (Real.rpow_nonneg (Study03.kn k.2 m).le _)

private theorem akMaskNonneg {m : ℕ} (a : ℝ) (d : ℕ) (k : Fin m × Fin m) :
    0 ≤ afMask a d k := by
  have sp := mul_pos (Arrival.sizePos k.1) (Arrival.sizePos k.2)
  unfold afMask
  split <;> positivity

/-- Even if every term in a group is adverse, it costs at most the null mass. -/
theorem akLossBound (n : ℕ) (ha : 0 < a) :
    ahLoss n a ≤
      (∑ k ∈ acPairs (n-1), aeW a k) * aeAvg (acPairs (n-1)) (aeV a) := by
  let s := acPairs (n-1)
  let μ := aeAvg s (aeV a)
  have mp : 0 ≤ μ := div_nonneg (sum_nonneg fun k _ => akIncNonneg a k) (Nat.cast_nonneg _)
  calc
    _ ≤ ∑ d ∈ Icc 1 (n-1), afJ a d * ∑ k ∈ s, afMask a d k * μ := by
      refine sum_le_sum fun d hd => ?_
      have jp := (afJPos ha (mem_Icc.mp hd).1).le
      apply max_le
      · rw [afPart, ← mul_neg, ← sum_neg_distrib]
        refine mul_le_mul_of_nonneg_left (sum_le_sum fun k _ => ?_) jp
        rw [← mul_neg, neg_sub]
        exact mul_le_mul_of_nonneg_left (sub_le_self _ (akIncNonneg a k)) (akMaskNonneg a d k)
      · exact mul_nonneg jp (sum_nonneg fun k _ => mul_nonneg (akMaskNonneg a d k) mp)
    _ = _ := by
      unfold s μ
      simp only [afEdge ha, sum_mul, mul_sum, mul_assoc]
      exact sum_comm

attribute [local irreducible] ahRaw ahCross afPart afJ ahBoxDen ahLoss aeW aeV acPairs

theorem akSeventeen : 274/1000 < afPart 101 (15/16) 17 := by
  have j : 20181/100 < afJ (15/16) 17 := by
    have h := afJSum (by norm_num : (0:ℝ)<15/16) (by decide : 0 < 17)
    have prim : Nat.Prime 17 := by decide
    rw [Nat.Prime.divisors prim,sum_insert (by decide),sum_singleton,ahUnit] at h
    by_contra! bad
    have t := pow_le_pow_left₀ (show 0 ≤ (↑(17:ℕ):ℝ) ^ (2 * (15/16:ℝ)) by positivity)
      (show (↑(17:ℕ):ℝ) ^ (2 * (15/16:ℝ)) ≤ 20281/100 by linarith only [bad,h]) 8
    rw [← Real.rpow_mul_natCast (by positivity),
      show 2 * (15/16:ℝ) * (↑(8:ℕ):ℝ) = (↑(15:ℕ):ℝ) by norm_num,
      Real.rpow_natCast] at t
    norm_num at t
  have u := akCertX
  have l := akCertY
  rw [ahLink] at l u
  rw [ahPart]
  have m := (mul_le_mul_of_nonneg_left u
    (show 0 ≤ ahMu by linarith only [ahMeanFloor])).trans
    (mul_le_mul_of_nonneg_right aiMeanUpper (by norm_num))
  refine lt_of_lt_of_le ?_ (mul_le_mul j.le (sub_le_sub l m) (by norm_num)
    (afJPos (by norm_num) (by decide)).le)
  norm_num

theorem akAlone : ahDom 102 (15/16) {17} ∧
    39 * ahNet 102 (15/16) {1,2} < ahNet 102 (15/16) {17} := by
  have t := mul_le_mul aiEdgeUpper aiMeanUpper
    (by linarith only [ahMeanFloor]) (by norm_num)
  have b : ahLoss 102 (15/16) ≤ (404:ℝ)*(26/100000) := by
    refine (akLossBound 102 (by norm_num : (0:ℝ)<15/16)).trans ?_
    change (∑ k ∈ acPairs 101, aeW (15/16) k) * ahMu ≤ _
    exact t
  rw [ahDom,ahNet,ahNet,sum_singleton,sum_insert (by decide),sum_singleton]
  exact ⟨by linarith only [akSeventeen,b],
    by linarith only [akSeventeen,ahComponents.1,ahComponents.2.1]⟩

#print axioms akSeventeen
#print axioms akAlone
end Pairing.Work.Growth
