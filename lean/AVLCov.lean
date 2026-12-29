import ATLLower
import ABScale
import ABIdentity
import ABLogHits
noncomputable section
namespace Pairing.Work.Growth
open Finset ArithmeticFunction
open scoped ArithmeticFunction
set_option maxHeartbeats 2200000
set_option maxRecDepth 12000
variable {m : ℕ}

private theorem avlReplace (f g h : ℕ → ℝ) (e : ∀ i < m, g i = h i) :
    abCross m f g = abCross m f h := by
  unfold abCross
  rw [sum_congr (s₁ := range m) rfl (show ∀ i ∈ range m, f i * g i = f i * h i from
    fun i hi => congrArg (f i * ·) (e i (mem_range.mp hi))),
    sum_congr (s₁ := range m) rfl (show ∀ i ∈ range m, g i = h i from
    fun i hi => e i (mem_range.mp hi))]

private theorem avlMainTerm (hm : 1023 ≤ m) (even : 2 ∣ m+1) :
    let L := Real.log (↑(m+1 : ℕ) : ℝ)
    22/100 * (m:ℝ)^3 - 4*(m:ℝ)^2*L^2 ≤ 4*abCross m (abGRow m) (abIn m) := by
  intro L
  let w := fun d => vonMangoldt d * ((m / d : ℕ) : ℝ)
  let v := fun d => vonMangoldt d * abHit d m
  have hw (d) : 0 ≤ w d := mul_nonneg vonMangoldt_nonneg (by positivity)
  have hv (d) : 0 ≤ v d := mul_nonneg vonMangoldt_nonneg (by unfold abHit; split <;> norm_num)
  have lo := abMixLo m (range (m+1)) (range (m+2)) w v hw hv
    (mem_range.mpr (by omega)) (mem_range.mpr (by omega)) (abHitBound m)
  have e2 : abCross m (abHit 2) (abHit 2) =
      (m:ℝ)*((m/2 : ℕ):ℝ) - ((m/2 : ℕ):ℝ) * ((m/2 : ℕ):ℝ) := by
    have u (i : ℕ) : abHit 2 i * abHit 2 i = abHit 2 i := by
      unfold abHit; split <;> norm_num
    unfold abCross
    simp_rw [u, abHits]
  have ew : w 2 = Real.log 2 * ((m/2:ℕ):ℝ) := by
    simp [w, vonMangoldt_apply_prime Nat.prime_two]
  have ev : v 2 = Real.log 2 := by
    simp [v, abHit, even, vonMangoldt_apply_prime Nat.prime_two]
  have u : (∑ d ∈ range (m+1), w d) = abSum m := abGTotal m
  have z : (∑ d ∈ range (m+2), v d) = L := abInTotal m
  rw [u,z,e2,ew,ev] at lo
  have lp : 0 ≤ L := Real.log_nonneg (by exact_mod_cast (show 1 ≤ m+1 by omega))
  have ep := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (abSumBound (m:=m) (by omega)) lp) (Nat.cast_nonneg (α:=ℝ) m)
  rw [abSym, avlReplace (abIn m) (abGRow m) (abMix (range (m+1)) w) (abGRowExpand m),
    abSym, avlReplace _ (abIn m) (abMix (range (m+2)) v) (fun i _ => abGExpand i m)]
  change abSum m * L * m ≤ (m:ℝ) * L * L * m at ep
  linarith only [lo,abParity hm,ep]

/-- Retain the stronger finite covariance bound available on the smaller size interval. -/
theorem avlCov (hm : 99999 ≤ m) (up : m+1 ≤ 5000000) (even : 2 ∣ m+1) : 12/5 < abC m := by
  have h2 : 2 ≤ m := by omega
  have mp : (2:ℝ) ≤ m := by exact_mod_cast h2
  let L := Real.log (↑(m+1 : ℕ) : ℝ)
  let B := (m:ℝ)*(1 + L/2)
  have lp : 0 ≤ L := Real.log_nonneg (by exact_mod_cast (show 1 ≤ m+1 by omega))
  have bp : 0 ≤ B := by unfold B; positivity
  have row : abCross m abLog (abGRow m) ≤ (m:ℝ)*L*B := by
    let w := fun d => vonMangoldt d * ((m / d : ℕ) : ℝ)
    rw [avlReplace abLog (abGRow m) (abMix (range (m+1)) w) (abGRowExpand m)]
    refine (abMixHi m abLog _ w (fun d => mul_nonneg vonMangoldt_nonneg (by positivity))
      B (abLogHits h2)).trans ?_
    rw [show (∑ d ∈ range (m+1), w d) = abSum m from abGTotal m]
    exact mul_le_mul_of_nonneg_right (abSumBound h2) bp
  have inc : abCross m abLog (abIn m) ≤ L*B := by
    let v := fun d => vonMangoldt d * abHit d m
    rw [avlReplace abLog (abIn m) (abMix (range (m+2)) v) (fun i _ => abGExpand i m)]
    have hv (d) : 0 ≤ v d := mul_nonneg vonMangoldt_nonneg (by unfold abHit; split <;> norm_num)
    exact (abMixHi m abLog _ v hv B (abLogHits h2)).trans_eq
      (congrArg (· * B) (abInTotal m))
  have vl : (m:ℝ)^2 - m*(L^2+2*L+2) ≤ abCross m abLog abLog := by
    have ml : Real.log m ≤ L := Real.log_le_log (by positivity) (by exact_mod_cast Nat.le_succ m)
    have pm := Real.log_nonneg (show (1:ℝ) ≤ m by linarith)
    have a := pow_le_pow_left₀ pm ml 2
    exact le_trans (sub_le_sub_left (mul_le_mul_of_nonneg_left
      (by linarith only [a,ml] : (Real.log m)^2 + 2*Real.log m + 2 ≤ L^2+2*L+2)
      (Nat.cast_nonneg m)) _) (abVar h2)
  have eq := abIdentity h2
  rw [abExpand] at eq
  have h := avlMainTerm (m:=m) (by omega) even

  have lu : L ≤ 16 := by
    have h1 := Real.log_le_log (by positivity) (show (↑(m+1 : ℕ):ℝ) ≤ 2^23 from by
      exact_mod_cast (show m+1 ≤ 2^23 by omega))
    rw [Real.log_pow] at h1
    push_cast at h1
    unfold L
    push_cast
    linarith only [h1,Real.log_two_lt_d9]
  have scale : 7*L^2 + 6*L + 2 ≤ (2/100:ℝ)*m := by
    linarith only [lu,pow_le_pow_left₀ lp lu 2,show (99999:ℝ) ≤ m by exact_mod_cast hm]
  change 22/100*(m:ℝ)^3 - 4*(m:ℝ)^2*L^2 ≤ 4*abCross m (abGRow m) (abIn m) at h
  have ms : 0 < (m:ℝ)^2 := by positivity
  apply (mul_lt_mul_iff_left₀ (show 0 < (m:ℝ)^2 * ((m:ℝ)-1) from
    mul_pos ms (by linarith))).mp
  rw [eq]
  unfold B at row inc
  linarith only [row, mul_le_mul_of_nonneg_left inc (Nat.cast_nonneg (α:=ℝ) m),
    mul_le_mul_of_nonneg_left vl (Nat.cast_nonneg (α:=ℝ) m),h,
    mul_le_mul_of_nonneg_left scale ms.le,ms]

#print axioms avlCov
end Pairing.Work.Growth


