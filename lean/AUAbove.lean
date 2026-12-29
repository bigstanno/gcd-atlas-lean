import AUThird
import AUHMain
import AUFThird
noncomputable section
namespace Pairing.Work.Growth
open Finset Board Filter
open scoped Topology
set_option maxHeartbeats 3000000
variable {m n p q : ℕ} {a : ℝ}

private theorem auDrop {x y : ℝ} (big : y^2 ≤ x) (py : 0 < y) (ha : 1/3 ≤ a) :
    (x⁻¹)^a ≤ (x⁻¹)^(1/3:ℝ) * (1/y)^(2*(a-1/3)) := by
  have px : 0 < x := lt_of_lt_of_le (by positivity) big
  have h : x⁻¹ ≤ (1/y)^2 := by
    rw [div_pow, one_pow, ← one_div x]
    exact one_div_le_one_div_of_le (by positivity) big
  rw [Real.rpow_mul (by positivity : (0:ℝ) ≤ 1/y),Real.rpow_two]
  calc
    _ = (x⁻¹)^(1/3:ℝ) * (x⁻¹)^(a-1/3) := by
      rw [← Real.rpow_add (by positivity),show (1:ℝ)/3+(a-1/3) = a by ring]
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (by positivity) h (sub_nonneg.mpr ha)) (by positivity)

theorem auThirdWeight (hq : q.Prime) (hit : q ∣ m+1)
    (k : Fin m × Fin m) (hk : k ∈ acPairs m)
    (miss : ¬ (q ∣ k.1.val+1 ∧ q ∣ k.2.val+1)) (ha : 1/3 ≤ a) :
    aeW a k * aeV a k ≤ aeW (1/3) k * aeV (1/3) k * (1/(2*(q:ℝ)))^(2*(a-1/3)) := by
  have big : (2*(q:ℝ))^2 ≤ acDen m k.1 k.2 k.1 k.2 := by exact_mod_cast auhGap hq hit k hk miss
  have qq := hq.pos
  rw [auObsDen,auObsDen]
  exact auDrop big (by positivity) ha

/-- Uniform in both primes, including p=q. Removing the q-copy
leaves only triangles with root at least 2q. -/
theorem auAbove (hp : p.Prime) (hq : q.Prime) (ha : 1/3 ≤ a) :
    0 ≤ atObs (2*(p*q)) a - atObs (2*p) a ∧
    atObs (2*(p*q)) a - atObs (2*p) a ≤ 18432 * (1/(2*(q:ℝ)))^(2*(a-1/3)) := by
  refine ⟨sub_nonneg.mpr (atCopy hq.pos hp.pos a),?_⟩
  let m := 2*(p*q)-1
  let S := (acPairs m).filter (fun k => q ∣ k.1.val+1 ∧ q ∣ k.2.val+1)
  let w (t : ℝ) (k : Fin m × Fin m) := aeW t k * aeV t k
  let r := (1/(2*(q:ℝ)))^(2*(a-1/3))
  have hpq : 1 ≤ 2*(p*q) := by have := Nat.mul_pos hp.pos hq.pos; omega
  have hit : q ∣ m+1 := by
    unfold m
    rw [Nat.sub_add_cancel hpq]
    exact dvd_mul_of_dvd_right (dvd_mul_left _ _) _
  have pos (i j : ℕ) : 0 ≤ Arrival.kernel (1/3) i j := by
    rw [Halves.power]
    exact Real.rpow_nonneg (Study03.kn _ _).le _
  have sub : S ⊆ acPairs m := filter_subset _ _
  have decomp : atObs (2*(p*q)) a - atObs (2*p) a = ∑ k ∈ acPairs m \ S, w a k := by
    rw [auhCopy hp.pos hq.pos a]
    change (∑ k ∈ acPairs m, w a k) - ∑ k ∈ S, w a k = _
    rw [← sum_sdiff sub,add_sub_cancel_right]
  rw [decomp]
  calc
    _ ≤ ∑ k ∈ acPairs m \ S, w (1/3) k * r := by
      refine sum_le_sum fun k h => ?_
      obtain ⟨hk,miss⟩ := mem_sdiff.mp h
      exact auThirdWeight hq hit k hk (fun t => miss (mem_filter.mpr ⟨hk,t⟩)) ha
    _ = (∑ k ∈ acPairs m \ S, w (1/3) k) * r := by rw [sum_mul]
    _ ≤ atObs (2*(p*q)) (1/3) * r := by
      refine mul_le_mul_of_nonneg_right ?_ (by unfold r; positivity)
      exact sum_le_sum_of_subset_of_nonneg sdiff_subset (fun k _ _ =>
        mul_nonneg (pos _ _) (mul_nonneg (pos _ _) (pos _ _)))
    _ ≤ 18432 * r := mul_le_mul_of_nonneg_right (auCritical hp hq) (by unfold r; positivity)

/-- The error tends uniformly to zero above any fixed positive distance
from one third, even if the second prime p is allowed to vary with q. -/
theorem auUniform {δ ε : ℝ} (hd : 0 < δ) (he : 0 < ε) :
    ∃ Q : ℕ, ∀ p q : ℕ, p.Prime → q.Prime → Q ≤ q → ∀ a : ℝ, 1/3+δ ≤ a →
      |atObs (2*(p*q)) a - atObs (2*p) a| < ε := by
  have t : Tendsto (fun q : ℕ => (18432:ℝ)/(q:ℝ)^(2*δ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop ((tendsto_rpow_atTop (by positivity : 0 < 2*δ)).comp
      (tendsto_natCast_atTop_atTop (R:=ℝ)))
  obtain ⟨Q,hQ⟩ := eventually_atTop.1 (t.eventually (gt_mem_nhds he))
  refine ⟨Q,fun p q hp hq h a ha => ?_⟩
  obtain ⟨lo,hi⟩ := auAbove hp hq (show 1/3 ≤ a by linarith)
  have qp : (1:ℝ) ≤ q := by exact_mod_cast hq.pos
  have qq : (0:ℝ) < q := by linarith
  rw [abs_of_nonneg lo]
  refine hi.trans_lt (lt_of_le_of_lt ?_ (hQ q h))
  change _ ≤ 18432/(q:ℝ)^(2*δ)
  have eq : (18432:ℝ)/(q:ℝ)^(2*δ) = 18432 * (1/(q:ℝ))^(2*δ) := by
    rw [Real.div_rpow (by norm_num : (0:ℝ) ≤ 1) qq.le,Real.one_rpow,mul_one_div]
  rw [eq]
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
  have u : (1:ℝ)/(2*q) ≤ 1/q := one_div_le_one_div_of_le qq (by linarith)
  have v : (1:ℝ)/q ≤ 1 := (div_le_one qq).mpr qp
  exact (Real.rpow_le_rpow (by positivity) u (by linarith : 0 ≤ 2*(a-1/3))).trans
    (Real.rpow_le_rpow_of_exponent_ge (by positivity) v (by linarith))


/-- For fixed p, the internal copy alone takes a share tending to one
at every fixed exponent above one third. -/
theorem auShare (hp : p.Prime) (pg : 3 ≤ p) (ha : 1/3 < a) {ε : ℝ} (he : 0 < ε) :
    ∃ Q : ℕ, ∀ q : ℕ, q.Prime → Q ≤ q →
      1-ε < atObs (2*p) a / atObs (2*(p*q)) a ∧
      atObs (2*p) a / atObs (2*(p*q)) a ≤ 1 := by
  have pos := atdMass a (show 4 ≤ 2*p by omega)
  obtain ⟨Q,h⟩ := auUniform (show 0 < a-1/3 by linarith) (mul_pos he pos)
  refine ⟨Q,fun q hq g => ?_⟩
  have l := atCopy hq.pos hp.pos a
  have t := pos.trans_le l
  have r := (le_abs_self _).trans_lt (h p q hp hq g a (by linarith))
  have b := mul_le_mul_of_nonneg_left l he.le
  exact ⟨(lt_div_iff₀ t).mpr (by linarith only [r,b]),(div_le_one t).mpr l⟩

#print axioms auThirdWeight
#print axioms auAbove
#print axioms auUniform
#print axioms auShare

end Pairing.Work.Growth
