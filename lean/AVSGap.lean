import AULaw
noncomputable section
namespace Pairing.Work.Growth
open Finset Board Filter
open scoped Topology
set_option maxHeartbeats 3000000
variable {m n p q : ℕ} {a : ℝ}

/-- A single first moment controls all three remainders. -/
theorem avsTail {ι : Type} {s t : Finset ι} {w : ι → ℝ} {M : ℝ}
    (sub : t ⊆ s) (pos : ∀ i ∈ s, 0 ≤ w i) (mass : ∑ i ∈ s, w i ≤ M)
    (gap : ∀ i ∈ t, w i ≤ 4/9) (ha : 1 ≤ a) :
    0 ≤ ∑ i ∈ t, w i ^ a ∧ ∑ i ∈ t, w i ^ a ≤ 9/4 * M * ((4:ℝ)/9)^a := by
  refine ⟨sum_nonneg fun i hi => Real.rpow_nonneg (pos i (sub hi)) _,?_⟩
  calc
    _ ≤ ∑ i ∈ t, w i * (((4:ℝ)/9)^(a-1)) := by
      refine sum_le_sum fun i hi => ?_
      have b := pos i (sub hi)
      rcases b.eq_or_lt with e|e
      · rw [← e,Real.zero_rpow (by linarith : a ≠ 0),zero_mul]
      have h := Real.rpow_add e 1 (a-1)
      rw [show 1+(a-1)=a by ring,Real.rpow_one] at h
      rw [h]
      exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow b (gap i hi) (by linarith)) b
    _ ≤ M * (((4:ℝ)/9)^(a-1)) := by
      rw [← sum_mul]
      exact mul_le_mul_of_nonneg_right
        ((sum_le_sum_of_subset_of_nonneg sub fun i hi _ => pos i hi).trans mass)
        (by positivity)
    _ = _ := by
      rw [Real.rpow_sub (by norm_num : (0:ℝ) < 4/9), Real.rpow_one]
      ring

/-- Normalize the observed sum by the multiplicity eight. -/
theorem avsX (hp : p.Prime) (hq : q.Prime) (pg : 3 ≤ p) (far : 3*p ≤ 2*q)
    (ha : 1 ≤ a) :
    1 ≤ auS p q a / 8 ∧ auS p q a / 8 ≤ 1 + 288 * (p:ℝ)^2 * ((4:ℝ)/9)^a := by
  let m := 2*(p*q)-1
  let s := acPairs m
  let D := (2*p)^2
  let d (k : Fin m × Fin m) := acDen m k.1 k.2 k.1 k.2
  let w (k : Fin m × Fin m) := (D:ℝ) / (d k:ℝ)
  let t := s.filter (fun k => d k ≠ D)
  have le : p ≤ q := by omega
  have dp : 0 < D := by unfold D; positivity
  have same (b : ℝ) : auS p q b = ∑ k ∈ s, (w k)^b := by
    unfold auS atObs
    rw [sum_mul]
    apply sum_congr rfl
    intro k _
    rw [auObsDen,← Real.mul_rpow (by positivity) (by positivity),mul_comm]
    simp only [w,d,m,D,div_eq_mul_inv]
  have mass : ∑ k ∈ s, w k ≤ 256 * (D:ℝ) := by
    have h := same 1
    simp only [Real.rpow_one,auS] at h
    rw [← h]
    exact mul_le_mul_of_nonneg_right (auMass hp hq).2 (by positivity)
  have gap (k) (hk : k ∈ t) : w k ≤ 4/9 := by
    obtain ⟨h,ne⟩ := mem_filter.mp hk
    have mem : d k ∈ acXs m := by
      rw [show d k = (acRoot m k.1 k.2)^2 by exact acSquareExact _ _ _]
      exact mem_image.mpr ⟨k,h,rfl⟩
    have lo := ((adOrder hp hq pg le).2.2.2.1 _ mem).resolve_left ne
    have nxt : 3*p ≤ adNext p q := by unfold adNext; split_ifs <;> omega
    have cmp : 9*D ≤ 4*d k := by
      have := (Nat.pow_le_pow_left nxt 2).trans lo
      unfold D
      nlinarith
    have pos : 0 < (d k:ℝ) := by exact_mod_cast acXsPos mem
    rw [show w k = (D:ℝ) / (d k:ℝ) from rfl, div_le_div_iff₀ pos (by norm_num),
      mul_comm _ (9:ℝ)]
    exact_mod_cast cmp
  obtain ⟨l,h⟩ := avsTail (filter_subset _ _) (fun i _ => by unfold w; positivity) mass gap ha
  have main : ∑ k ∈ s.filter (fun k => d k = D), (w k)^a = 8 := by
    have card : (s.filter (fun k => d k = D)).card = 8 := auEightScale hp pg hq.pos
    calc
      _ = ∑ _k ∈ s.filter (fun k => d k = D), (1:ℝ) := by
        refine sum_congr rfl fun i hi => ?_
        unfold w
        rw [(mem_filter.mp hi).2,div_self (by positivity),Real.one_rpow]
      _ = _ := by simp [card]
  have eq : auS p q a = 8 + ∑ i ∈ t, w i^a := by
    rw [same,← sum_filter_add_sum_filter_not s (fun k => d k = D),main]
  unfold D at h
  push_cast at h
  rw [eq]
  constructor <;> linarith only [l,h]

#print axioms avsTail
#print axioms avsX
end Pairing.Work.Growth
