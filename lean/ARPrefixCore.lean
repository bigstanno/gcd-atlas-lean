import ARHarm
import ANWPart

noncomputable section
namespace Pairing.Work.Growth
open Finset
set_option maxHeartbeats 1800000

private theorem arPrefixCast (m : ℕ) (f : ℕ → ℕ) :
    (alIntSum m f : ℝ) = ∑ i ∈ range m, (f i : ℝ) := by
  unfold alIntSum
  induction m with
  | zero => simp
  | succ m ih => simp [List.range_succ, sum_range_succ, ih]

/-- Sum the pointwise enclosures for (1/k)^(3/b). The upper sum pays
one unit of the integer scale at every label, including k=1. -/
theorem arPrefixBounds {m b t v : ℕ} (bp : 0 < b)
    (ok : alOK m 3 b t (fun _ => 1) (fun i => i+1) = true)
    (total : alIntSum m (alDigit t) = v) :
    (v:ℝ)/1000000000000 ≤ arH m ((3:ℝ)/b) ∧
    arH m ((3:ℝ)/b) ≤ (↑(v+m:ℕ):ℝ)/1000000000000 := by
  have point (i : ℕ) (hi : i ∈ range m) :
      (alDigit t i:ℝ) ≤ 1000000000000 * ahPower 1 ((3:ℝ)/b) i ∧
      1000000000000 * ahPower 1 ((3:ℝ)/b) i ≤ (alDigit t i:ℝ)+1 := by
    have h := alRoot bp ok (mem_range.mp hi)
    norm_num [ahPower, alD] at h ⊢
    exact h
  have dp : (0:ℝ) < 1000000000000 := by norm_num
  rw [← total, Nat.cast_add, arPrefixCast, arH, div_le_iff₀ dp, le_div_iff₀ dp,
    mul_comm _ (1000000000000:ℝ), mul_sum]
  refine ⟨sum_le_sum (fun i hi => (point i hi).1), ?_⟩
  simpa only [sum_add_distrib,sum_const,card_range,nsmul_eq_mul,mul_one] using
    (sum_le_sum (s:=range m) fun i hi => (point i hi).2)

#print axioms arPrefixBounds
end Pairing.Work.Growth
