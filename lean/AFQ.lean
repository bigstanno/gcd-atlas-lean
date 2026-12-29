import AFRow
noncomputable section
namespace Pairing.Work.Growth
open Finset Board
set_option maxHeartbeats 2200000
variable {p q : ℕ} {a : ℝ}

theorem afQPositive (hp : p.Prime) (hq : q.Prime) (pg : 3 ≤ p) (le : p ≤ q)
    (ha : 0 < a) (ua : a ≤ 1) : 0 < afPart (2*(p*q)-1) a q := by
  let m := 2*(p*q)-1
  let f (i : Fin m) := afCostBoundQ p - afCost p (i.val/q)
  let w (i : Fin m) := afSel a q i
  let r := afR p a * (a / afCostBoundQ p)
  let g (k : Fin m × Fin m) := r * (w k.1 * w k.2 * (f k.1 + f k.2))
  have ll : 0 ≤ ∑ k ∈ acPairs m, g k := by
    unfold g
    rw [← mul_sum,afMarginal]
    exact mul_nonneg (afRPos p pg a ha).le (mul_nonneg (by norm_num)
      (afRow hp pg hq.pos ha))
  let h (k : Fin m × Fin m) := afMask a q k * (aeV a k - aeAvg (acPairs m) (aeV a))
  have good (k : Fin m × Fin m) (u : q ∣ k.1.val+1) (v : q ∣ k.2.val+1) :
      g k < h k := by
    have mp : 0 < afMask a q k := by
      rw [afMask,ite_eq_left ⟨u,v⟩]
      exact inv_pos.mpr (Real.rpow_pos_of_pos (mul_pos (Arrival.sizePos _) (Arrival.sizePos _)) a)
    unfold g h w
    rw [← afMaskEq a q k,mul_left_comm r]
    exact mul_lt_mul_of_pos_left (afQTangent hp hq pg le ha ua k u v) mp
  refine mul_pos (afJPos ha hq.pos) (ll.trans_lt (show (∑ k ∈ acPairs m, g k) <
    ∑ k ∈ acPairs m, h k from ?_))
  apply sum_lt_sum
  · intro k _
    by_cases d : q ∣ k.1.val+1 ∧ q ∣ k.2.val+1
    · exact (good k d.1 d.2).le
    · unfold h g w
      rw [← afMaskEq a q k,afMask,ite_eq_right d]
      simp
  · have big : 3*q ≤ p*q := Nat.mul_le_mul_right _ pg
    let i : Fin m := ⟨q-1,by unfold m; omega⟩
    let j : Fin m := ⟨2*q-1,by unfold m; omega⟩
    have ne : i ≠ j := by
      intro e
      have he : q-1 = 2*q-1 := congrArg Fin.val e
      omega
    refine ⟨(i,j),mem_filter.mpr ⟨mem_univ _,ne⟩,good _ ?_ ?_⟩
    · change q ∣ q-1+1
      rw [Nat.sub_add_cancel hq.pos]
    · change q ∣ 2*q-1+1
      rw [Nat.sub_add_cancel (by omega)]
      exact dvd_mul_left _ _

#print axioms afQPositive
end Pairing.Work.Growth
