import AUHGap
import AUHCopy
noncomputable section
namespace Pairing.Work.Growth
open Finset Board
set_option maxHeartbeats 650000
variable {m p q : ℕ} {a : ℝ}

/-- Uniform in both primes, including p=q. Removing the q-copy
leaves only triangles with root at least 2q. -/
theorem auhHigh (hp : p.Prime) (hq : q.Prime) (ha : 1/2 ≤ a) :
    0 ≤ atObs (2*(p*q)) a - atObs (2*p) a ∧
    atObs (2*(p*q)) a - atObs (2*p) a ≤ 256 * (1/(2*(q:ℝ)))^(2*(a-1/2)) := by
  refine ⟨sub_nonneg.mpr (atCopy hq.pos hp.pos a),?_⟩
  let m := 2*(p*q)-1
  let S := (acPairs m).filter (fun k => q ∣ k.1.val+1 ∧ q ∣ k.2.val+1)
  let w (t : ℝ) (k : Fin m × Fin m) := aeW t k * aeV t k
  let r := (1/(2*(q:ℝ)))^(2*(a-1/2))
  have hpq : 1 ≤ 2*(p*q) := by have := Nat.mul_pos hp.pos hq.pos; omega
  have hit : q ∣ m+1 := by
    unfold m
    rw [Nat.sub_add_cancel hpq]
    exact dvd_mul_of_dvd_right (dvd_mul_left _ _) _
  have pos (i j : ℕ) : 0 ≤ Arrival.kernel (1/2) i j := by
    rw [Halves.power]
    exact Real.rpow_nonneg (Study03.kn _ _).le _
  have sub : S ⊆ acPairs m := filter_subset _ _
  have decomp : atObs (2*(p*q)) a - atObs (2*p) a = ∑ k ∈ acPairs m \ S, w a k := by
    rw [auhCopy hp.pos hq.pos a]
    change (∑ k ∈ acPairs m, w a k) - ∑ k ∈ S, w a k = _
    rw [← sum_sdiff sub,add_sub_cancel_right]
  rw [decomp]
  calc
    _ ≤ ∑ k ∈ acPairs m \ S, w (1/2) k * r := by
      refine sum_le_sum fun k h => ?_
      obtain ⟨hk,miss⟩ := mem_sdiff.mp h
      exact auhWeight hq hit k hk (fun t => miss (mem_filter.mpr ⟨hk,t⟩)) ha
    _ = (∑ k ∈ acPairs m \ S, w (1/2) k) * r := by rw [sum_mul]
    _ ≤ atObs (2*(p*q)) (1/2) * r := by
      refine mul_le_mul_of_nonneg_right ?_ (by unfold r; positivity)
      exact sum_le_sum_of_subset_of_nonneg sdiff_subset (fun k _ _ =>
        mul_nonneg (pos _ _) (mul_nonneg (pos _ _) (pos _ _)))
    _ ≤ 256 * r := mul_le_mul_of_nonneg_right (auhHalf hp hq) (by unfold r; positivity)

theorem auhFive (hq : q.Prime) (ha : 1/2 ≤ a) :
    0 ≤ atObs (2*(3*q)) a - atObs 6 a ∧
    atObs (2*(3*q)) a - atObs 6 a ≤ 256 * ((1:ℝ)/q)^(a-1/2) := by
  obtain ⟨lo,hi⟩ := auhHigh (by decide : Nat.Prime 3) hq ha
  have qp : (1:ℝ) ≤ q := by exact_mod_cast hq.pos
  refine ⟨lo,hi.trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))⟩
  refine (Real.rpow_le_rpow (by positivity) (one_div_le_one_div_of_le
    (by positivity : (0:ℝ) < q) (by linarith : (q:ℝ) ≤ 2*q)) (by linarith : 0 ≤ 2*(a-1/2))).trans ?_
  exact Real.rpow_le_rpow_of_exponent_ge (by positivity) (one_div_le_one_div_of_le
    (by norm_num : (0:ℝ) < 1) qp |>.trans (by norm_num)) (by linarith)

open Filter
open scoped Topology

/-- The error tends uniformly to zero above any fixed positive distance
from a half, even if the second prime p is allowed to vary with q. -/
theorem auhUniform {δ ε : ℝ} (hd : 0 < δ) (he : 0 < ε) :
    ∃ Q : ℕ, ∀ p q : ℕ, p.Prime → q.Prime → Q ≤ q → ∀ a : ℝ, 1/2+δ ≤ a →
      |atObs (2*(p*q)) a - atObs (2*p) a| < ε := by
  have t : Tendsto (fun q : ℕ => (256:ℝ)/(q:ℝ)^(2*δ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop ((tendsto_rpow_atTop (by positivity : 0 < 2*δ)).comp
      (tendsto_natCast_atTop_atTop (R:=ℝ)))
  obtain ⟨Q,hQ⟩ := eventually_atTop.1 (t.eventually (gt_mem_nhds he))
  refine ⟨Q,fun p q hp hq h a ha => ?_⟩
  obtain ⟨lo,hi⟩ := auhHigh hp hq (show 1/2 ≤ a by linarith)
  have qp : (1:ℝ) ≤ q := by exact_mod_cast hq.pos
  have qq : (0:ℝ) < q := by linarith
  rw [abs_of_nonneg lo]
  refine hi.trans_lt (lt_of_le_of_lt ?_ (hQ q h))
  change _ ≤ 256/(q:ℝ)^(2*δ)
  have eq : (256:ℝ)/(q:ℝ)^(2*δ) = 256 * (1/(q:ℝ))^(2*δ) := by
    rw [Real.div_rpow (by norm_num : (0:ℝ) ≤ 1) qq.le,Real.one_rpow,mul_one_div]
  rw [eq]
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
  have u : (1:ℝ)/(2*q) ≤ 1/q := one_div_le_one_div_of_le qq (by linarith)
  have v : (1:ℝ)/q ≤ 1 := (div_le_one qq).mpr qp
  exact (Real.rpow_le_rpow (by positivity) u (by linarith : 0 ≤ 2*(a-1/2))).trans
    (Real.rpow_le_rpow_of_exponent_ge (by positivity) v (by linarith))

#print axioms auhUniform
#print axioms auhHigh
#print axioms auhFive
end Pairing.Work.Growth
