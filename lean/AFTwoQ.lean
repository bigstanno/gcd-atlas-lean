import AFQ
noncomputable section
namespace Pairing.Work.Growth
open Finset Board
set_option maxHeartbeats 1800000
variable {p q : ℕ} {a : ℝ}

theorem afEvenCost (pg : 3 ≤ p) (hq : 0 < q) (i : Fin (2*(p*q)-1))
    (di : 2*q ∣ i.val+1) : afCost p (i.val/q) ≤ afCostBoundQ p := by
  obtain ⟨j,hj⟩ := di
  have jp : 0 < j := Nat.pos_of_ne_zero (by rintro rfl; simp at hj)
  have hj' : j < p := by
    apply (Nat.mul_lt_mul_left (show 0 < 2*q by omega)).mp
    rw [← hj,show 2*q*p = 2*(p*q) by ring]
    omega
  have eq : i.val / q = 2*j-1 := by
    have h : afIndex q (2*j-1) = i.val := by
      apply Nat.succ.inj
      change afIndex q (2*j-1)+1 = i.val+1
      rw [afIndexEq hq,Nat.sub_add_cancel (by omega),hj]
      ring
    exact h ▸ afIndexDiv hq (2*j-1)
  have hi : i.val/q + 1 = 2*j := by omega
  have gd : 2 ∣ Nat.gcd (i.val/q + 1) (2*p) :=
    Nat.dvd_gcd (by rw [hi]; exact dvd_mul_right _ _) (dvd_mul_right _ _)
  have gl : (2:ℝ) ≤ Nat.gcd (i.val/q + 1) (2*p) :=
    by exact_mod_cast Nat.le_of_dvd (Nat.gcd_pos_of_pos_left (2*p) (Nat.succ_pos _)) gd
  have il : ((i.val/q : ℕ):ℝ)+1 ≤ 2*(p:ℝ) := by exact_mod_cast (show i.val/q + 1 ≤ 2*p by omega)
  have pp : (3:ℝ) ≤ p := by exact_mod_cast pg
  rw [afCost,div_le_iff₀ (by positivity)]
  have bp : 0 ≤ afCostBoundQ p := by unfold afCostBoundQ; linarith
  refine il.trans (le_trans ?_ (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) gl 2) bp))
  unfold afCostBoundQ
  linarith

theorem afTwoQPositive (hp : p.Prime) (hq : q.Prime) (pg : 3 ≤ p) (le : p ≤ q)
    (ha : 0 < a) (ua : a ≤ 1) : 0 < afPart (2*(p*q)-1) a (2*q) := by
  let m := 2*(p*q)-1
  let h (k : Fin m × Fin m) := afMask a (2*q) k * (aeV a k - aeAvg (acPairs m) (aeV a))
  have good (k : Fin m × Fin m) (u : 2*q ∣ k.1.val+1) (v : 2*q ∣ k.2.val+1) :
      0 < h k := by
    have mp : 0 < afMask a (2*q) k := by
      rw [afMask,ite_eq_left ⟨u,v⟩]
      exact inv_pos.mpr (Real.rpow_pos_of_pos (mul_pos (Arrival.sizePos _) (Arrival.sizePos _)) a)
    have tq := afQTangent hp hq pg le ha ua k
      ((dvd_mul_left q 2).trans u) ((dvd_mul_left q 2).trans v)
    exact mul_pos mp ((mul_nonneg (afRPos p pg a ha).le
      (add_nonneg (sub_nonneg.mpr (afEvenCost pg hq.pos k.1 u))
        (sub_nonneg.mpr (afEvenCost pg hq.pos k.2 v)))).trans_lt tq)
  refine mul_pos (afJPos ha (by omega)) (show 0 < ∑ k ∈ acPairs m, h k from ?_)
  apply sum_pos'
  · intro k _
    by_cases d : 2*q ∣ k.1.val+1 ∧ 2*q ∣ k.2.val+1
    · exact (good k d.1 d.2).le
    · unfold h
      rw [afMask,ite_eq_right d,zero_mul]
  · have big : 3*q ≤ p*q := Nat.mul_le_mul_right _ pg
    let i : Fin m := ⟨2*q-1,by unfold m; omega⟩
    let j : Fin m := ⟨4*q-1,by unfold m; omega⟩
    have ne : i ≠ j := by
      intro e
      have he : 2*q-1 = 4*q-1 := congrArg Fin.val e
      omega
    refine ⟨(i,j),mem_filter.mpr ⟨mem_univ _,ne⟩,good _ ?_ ?_⟩
    · change 2*q ∣ 2*q-1+1
      rw [Nat.sub_add_cancel (by omega)]
    · change 2*q ∣ 4*q-1+1
      rw [Nat.sub_add_cancel (by omega)]
      exact ⟨2,by ring⟩

#print axioms afTwoQPositive
end Pairing.Work.Growth
