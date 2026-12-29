import AUDShares
import AUHGap
import AUMass

noncomputable section
namespace Pairing.Work.Growth
open Finset Board Filter
open scoped Topology
set_option maxHeartbeats 1250000
variable {q : ℕ} {a : ℝ}

private theorem audGap {d x : ℝ} (hx : 0 < x) (b : x^2 ≤ d) (ha : 1/4 ≤ a) :
    (d⁻¹)^a ≤ (d⁻¹)^(1/4:ℝ) * x^(-(2*(a-1/4))) := by
  have dp : 0 < d := lt_of_lt_of_le (by positivity) b
  rw [Real.inv_rpow dp.le,Real.inv_rpow dp.le,← Real.rpow_neg dp.le,
    ← Real.rpow_neg dp.le]
  have e := Real.rpow_le_rpow_of_nonpos (by positivity) b
    (show -(a-1/4) ≤ 0 by linarith)
  rw [← Real.rpow_two,← Real.rpow_mul hx.le,mul_neg] at e
  exact le_trans (le_of_eq (by rw [← Real.rpow_add dp]; ring_nf))
    (mul_le_mul_of_nonneg_left e (show 0 ≤ d^(-(1/4:ℝ)) by positivity))

/-- The twenty copy pairs are the only retained mass that can persist
at the one-third endpoint. At a quarter, the retained bound is 770. -/
theorem audMixed (hq : q.Prime) (ha : 1/4 ≤ a) :
    0 ≤ aufRetained q a - atObs 6 a ∧
    aufRetained q a - atObs 6 a ≤ 770 * (2*(q:ℝ))^(-(2*(a-1/4))) := by
  have qp := hq.pos
  refine ⟨sub_nonneg.mpr (audRetained qp _),?_⟩
  let m := 6*q-1
  let T := (acPairs m).filter (fun k => q ∣ k.1.val+1 ∧ q ∣ k.2.val+1)
  let W (b : ℝ) (k : Fin m × Fin m) := aeW b k * aeV b k
  let r := (2*(q:ℝ))^(-(2*(a-1/4)))
  have eq : atObs 6 a = ∑ k ∈ T, W a k := by
    have h := auhCopy (p:=3) (by decide) qp a
    dsimp only at h
    rw [show 2*(3*q)=6*q by ring] at h
    exact h
  have sub : T ⊆ aufPairs q := by
    intro k h
    obtain ⟨hk,hi,_⟩ := mem_filter.mp h
    exact mem_filter.mpr ⟨hk,Or.inl hi⟩
  have hit : q ∣ m+1 := by
    unfold m
    rw [Nat.sub_add_cancel (by omega : 1 ≤ 6*q)]
    exact dvd_mul_left _ _
  have cap : aufRetained q (1/4) ≤ 770 := by
    have h := aufStrongMass hq (show (0:ℝ) ≤ 1/4 by norm_num)
    rw [show (1:ℝ)-4*(1/4)=0 by norm_num,Real.rpow_zero] at h
    exact h.trans (by norm_num)
  rw [eq]
  change (∑ k ∈ aufPairs q, W a k) - ∑ k ∈ T, W a k ≤ _
  rw [← sum_sdiff sub,add_sub_cancel_right]
  calc
    _ ≤ ∑ k ∈ aufPairs q \ T, W (1/4) k * r := by
      refine sum_le_sum fun k h => ?_
      obtain ⟨hp,miss⟩ := mem_sdiff.mp h
      have hk := (mem_filter.mp hp).1
      have gap := auhGap hq hit k hk (fun t => miss (mem_filter.mpr ⟨hk,t⟩))
      unfold W
      rw [auObsDen,auObsDen]
      exact audGap (x:=2*(q:ℝ)) (by positivity) (by exact_mod_cast gap) ha
    _ = (∑ k ∈ aufPairs q \ T, W (1/4) k) * r := by rw [sum_mul]
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_right _ (show 0 ≤ r by unfold r; positivity)
      refine le_trans ?_ cap
      exact sum_le_sum_of_subset_of_nonneg sdiff_subset (fun k _ _ => by unfold W; rw [auObsDen]; positivity)

theorem audMixedLimit {ε : ℝ} (ep : 0 < ε) :
    ∃ Q : ℕ, ∀ q : ℕ, q.Prime → Q ≤ q → ∀ a : ℝ, 1/3 ≤ a →
      0 ≤ aufRetained q a - atObs 6 a ∧ aufRetained q a - atObs 6 a < ε := by
  have lim : Tendsto (fun q : ℕ => 770 * (q:ℝ)^(-(1/6:ℝ))) atTop (𝓝 0) := by
    simpa only [mul_zero,Function.comp_def] using
      ((tendsto_rpow_neg_atTop (by norm_num : (0:ℝ) < 1/6)).comp
        (tendsto_natCast_atTop_atTop (R:=ℝ))).const_mul 770
  obtain ⟨Q,b⟩ := eventually_atTop.1 (lim.eventually (gt_mem_nhds ep))
  refine ⟨Q,fun q hq h a ha => ?_⟩
  obtain ⟨lo,hi⟩ := audMixed hq (show 1/4 ≤ a by linarith)
  have qp : (1:ℝ) ≤ q := by exact_mod_cast hq.pos
  refine ⟨lo,hi.trans_lt (lt_of_le_of_lt ?_ (b q h))⟩
  apply mul_le_mul_of_nonneg_left _ (by norm_num : (0:ℝ) ≤ 770)
  exact (Real.rpow_le_rpow_of_exponent_le (by linarith : 1 ≤ 2*(q:ℝ))
    (by linarith : -(2*(a-1/4)) ≤ -(1/6))).trans
    (Real.rpow_le_rpow_of_nonpos (by linarith) (by linarith) (by norm_num))

#print axioms audMixed
#print axioms audMixedLimit
end Pairing.Work.Growth
