import AALinear
import AASquare
noncomputable section
namespace Pairing.Work.Growth
open Board Finset Equiv Filter
open scoped Topology
set_option maxHeartbeats 3200000
set_option maxRecDepth 18000

open MeasureTheory

variable {m n : ℕ}
attribute [local irreducible] nScore zAtom

theorem aaCutSlope (σ : Perm (Fin m)) (x : ℝ) :
    HasDerivAt (fun y => zCut σ (-y)) (2 * aaOne σ x) x := by
  unfold zCut aaOne
  simp only [mul_sum]
  apply HasDerivAt.fun_sum
  intro i _
  apply HasDerivAt.fun_sum
  intro j _
  by_cases eq : i = j
  · simp only [ite_eq_left eq, mul_zero]
    exact hasDerivAt_const _ _
  · simp only [ite_eq_right eq,sub_neg_eq_add]
    have h := aaSquare (-Real.log (zAtom σ i j)) x
    simp only [sub_neg_eq_add] at h
    simp_rw [add_comm (Real.log (zAtom σ i j))]
    exact h

theorem aaGapSlope (n : ℕ) (x : ℝ) :
    HasDerivAt (fun y => zGap n (-y)) (2 * aaG (n-1) x) x := by
  have h : HasDerivAt (fun y => ∑ σ : Perm (Fin (n-1)), zCut σ (-y))
      (∑ σ : Perm (Fin (n-1)), 2 * aaOne σ x) x :=
    HasDerivAt.fun_sum fun σ _ => aaCutSlope σ x
  unfold aaG
  rw [mul_sub,← mul_div_assoc,mul_sum]
  exact (aaCutSlope 1 x).sub (h.div_const _)

theorem aaSomeSquare (hn : 4 ≤ n) (above : 1 < nScore 1 n) :
    ∃ x : ℝ, 0 < zGap n (-x) := by
  obtain ⟨C,p,h⟩ := zGapMoment n (show (0:ℝ)<1 by norm_num)
  rw [zScale n zero_lt_one,one_lt_div (zPos hn zero_lt_one 1).2] at above
  by_contra! no
  have neg : (∫ t : ℝ, Real.exp (1*t)*zGap n t) ≤ 0 := by
    apply integral_nonpos
    intro t
    have q := no (-t)
    rw [neg_neg] at q
    exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le q
  rw [h.2] at neg
  exact neg.not_gt (mul_pos p (sub_pos.mpr above))

theorem aaSomeLinear (hn : 4 ≤ n) (above : 1 < nScore 1 n) :
    ∃ x : ℝ, 0 < aaG (n-1) x := by
  obtain ⟨x,hx⟩ := aaSomeSquare hn above
  let r := Study03.unit3 (Study03.ell n)
  let y := min (x-1) (-Real.log r)
  have lt : y < x := (min_le_left _ _).trans_lt (by linarith)
  have lo : Real.log r ≤ -y := by unfold y; have := min_le_right (x-1) (-Real.log r); linarith
  have hy : zGap n (-y) ≤ 0 := by
    have zero : zCut (1 : Perm (Fin (n-1))) (-y) = 0 := by
      unfold zCut
      refine sum_eq_zero (fun i _ => sum_eq_zero (fun j _ => ?_))
      split
      · rfl
      · rename_i ne
        have a := (Real.log_le_log (zAtomPos 1 i j) (zCap hn i j ne)).trans lo
        rw [max_eq_right (sub_nonpos.mpr a)]
        norm_num
    unfold zGap
    rw [zero]
    apply sub_nonpos.mpr
    apply div_nonneg _ (Nat.cast_nonneg _)
    refine sum_nonneg fun σ _ => sum_nonneg fun i _ => sum_nonneg fun j _ => ?_
    split
    · exact le_rfl
    · exact sq_nonneg _
  have c : Continuous (fun a => zGap n (-a)) := continuous_iff_continuousAt.mpr
    (fun a => (aaGapSlope n a).continuousAt)
  obtain ⟨u,_,eq⟩ := exists_hasDerivAt_eq_slope _ (fun a => 2*aaG (n-1) a) lt c.continuousOn
    (fun a _ => aaGapSlope n a)
  have pos := div_pos (sub_pos.mpr (hy.trans_lt hx)) (sub_pos.mpr lt)
  rw [← eq] at pos
  exact ⟨u,by linarith only [pos]⟩

#print axioms aaCutSlope
#print axioms aaGapSlope
#print axioms aaSomeSquare
#print axioms aaSomeLinear
end Pairing.Work.Growth
