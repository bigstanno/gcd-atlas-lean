import ACCriterion

noncomputable section
namespace Pairing.Work.Growth
open Equiv Finset
set_option maxHeartbeats 1800000
set_option maxRecDepth 12000
attribute [local irreducible] aaG aaOne zAtom

theorem acContinuous (m : ℕ) : Continuous (aaG m) := by
  have co (σ : Perm (Fin m)) : Continuous (aaOne σ) := by
    unfold aaOne
    apply continuous_finsetSum
    intro i _
    apply continuous_finsetSum
    intro j _
    by_cases e : i=j <;> simp only [e, ↓reduceIte] <;> fun_prop
  unfold aaG
  exact (co 1).sub ((continuous_finsetSum univ (fun σ _ => co σ)).div_const
    (Fintype.card (Perm (Fin m)):ℝ))

/-- Strict positivity propagates through an observed-knot interval if both
endpoints are nonnegative and at least one is strictly positive. An
interior observed knot must itself be tested strictly. -/
theorem acStrictMiddle {m : ℕ} {a b c : ℝ} (ab : a < b) (bc : b < c)
    (pa : 0 ≤ aaG m a) (pc : 0 ≤ aaG m c)
    (strict : 0 < aaG m a ∨ 0 < aaG m c)
    (h : ∀ y ∈ acObsSet m, a < y → y < c → 0 < aaG m y) :
    0 < aaG m b := by
  classical
  by_cases hb : b ∈ acObsSet m
  · exact h b hb ab bc
  let l := insert a ((acObsSet m).filter (fun t => t < b))
  let r := insert c ((acObsSet m).filter (fun t => b < t))
  have ha : a ∈ l := mem_insert_self _ _
  have hc : c ∈ r := mem_insert_self _ _
  let x := l.max' ⟨a,ha⟩
  let z := r.min' ⟨c,hc⟩
  have ax : a ≤ x := le_max' _ _ ha
  have zc : z ≤ c := min'_le _ _ hc
  have xl : x ∈ l := max'_mem _ _
  have zr : z ∈ r := min'_mem _ _
  have xb : x < b := by
    rcases mem_insert.mp xl with e|u
    · exact e.trans_lt ab
    · exact (mem_filter.mp u).2
  have bz : b < z := by
    rcases mem_insert.mp zr with e|u
    · exact bc.trans_eq e.symm
    · exact (mem_filter.mp u).2
  have nx : 0 ≤ aaG m x ∧ (0 < aaG m a → 0 < aaG m x) := by
    rcases ax.eq_or_lt with e|lt
    · rw [← e]; exact ⟨pa,id⟩
    have p := h x (mem_filter.mp ((mem_insert.mp xl).resolve_left lt.ne')).1 lt (xb.trans bc)
    exact ⟨p.le,fun _ => p⟩
  have nz : 0 ≤ aaG m z ∧ (0 < aaG m c → 0 < aaG m z) := by
    rcases zc.eq_or_lt with e|lt
    · rw [e]; exact ⟨pc,id⟩
    have p := h z (mem_filter.mp ((mem_insert.mp zr).resolve_left lt.ne)).1 (ab.trans bz) lt
    exact ⟨p.le,fun _ => p⟩
  have gap (w : ℝ) (hw : w ∈ acObsSet m) : w ≤ x ∨ z ≤ w := by
    rcases lt_or_gt_of_ne (show w ≠ b from fun e => hb (e ▸ hw)) with lt|lt
    · exact Or.inl (le_max' l w (mem_insert_of_mem (mem_filter.mpr ⟨hw,lt⟩)))
    · exact Or.inr (min'_le r w (mem_insert_of_mem (mem_filter.mpr ⟨hw,lt⟩)))
  apply pos_of_mul_pos_right _ (sub_nonneg.mpr (xb.trans bz).le)
  refine lt_of_lt_of_le ?_ (acConcave xb bz gap)
  rcases strict with left|right
  · exact add_pos_of_pos_of_nonneg (mul_pos (sub_pos.mpr bz) (nx.2 left))
      (mul_nonneg (sub_nonneg.mpr xb.le) nz.1)
  · exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr bz.le) nx.1)
      (mul_pos (sub_pos.mpr xb) (nz.2 right))

#print axioms acContinuous
#print axioms acStrictMiddle
end Pairing.Work.Growth
