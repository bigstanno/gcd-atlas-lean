import ABMinimum

noncomputable section
namespace Pairing.Work.Growth
open Equiv Finset
set_option maxHeartbeats 1800000
set_option maxRecDepth 12000
attribute [local irreducible] aaG aaOne zAtom

/-- With nonnegative endpoints, a function concave between consecutive knots
can only be negative inside the interval if a knot has negative value. -/
theorem acAtKnot (s : Finset ℝ) (F : ℝ → ℝ) {a b c : ℝ}
    (ab : a < b) (bc : b < c) (pa : 0 ≤ F a) (nb : F b < 0) (pc : 0 ≤ F c)
    (conc : ∀ x y z : ℝ, x < y → y < z → (∀ w ∈ s, w ≤ x ∨ z ≤ w) →
      (z-y)*F x + (y-x)*F z ≤ (z-x)*F y) :
    ∃ y ∈ s, a < y ∧ y < c ∧ F y < 0 := by
  classical
  by_contra! h
  let l := insert a (s.filter (fun t => t ≤ b))
  let r := insert c (s.filter (fun t => b ≤ t))
  have ha : a ∈ l := mem_insert_self _ _
  have hc : c ∈ r := mem_insert_self _ _
  let x := l.max' ⟨a,ha⟩
  let z := r.min' ⟨c,hc⟩
  have ax : a ≤ x := le_max' _ _ ha
  have zc : z ≤ c := min'_le _ _ hc
  have xl : x ∈ l := max'_mem _ _
  have zr : z ∈ r := min'_mem _ _
  have xb : x ≤ b := by
    rcases mem_insert.mp xl with e|u
    · exact e.trans_le ab.le
    · exact (mem_filter.mp u).2
  have bz : b ≤ z := by
    rcases mem_insert.mp zr with e|u
    · exact bc.le.trans_eq e.symm
    · exact (mem_filter.mp u).2
  have nx : 0 ≤ F x := by
    rcases ax.eq_or_lt with e|lt
    · rwa [← e]
    · exact h x (mem_filter.mp ((mem_insert.mp xl).resolve_left lt.ne')).1 lt (xb.trans_lt bc)
  have nz : 0 ≤ F z := by
    rcases zc.eq_or_lt with e|lt
    · rwa [e]
    · exact h z (mem_filter.mp ((mem_insert.mp zr).resolve_left lt.ne)).1 (ab.trans_le bz) lt
  have xb' : x < b := xb.lt_of_ne (fun e => nb.not_ge (e ▸ nx))
  have bz' : b < z := bz.lt_of_ne (fun e => nb.not_ge (e.symm ▸ nz))
  have gap (w : ℝ) (hw : w ∈ s) : w ≤ x ∨ z ≤ w := by
    rcases le_total w b with le|le
    · exact Or.inl (le_max' l w (mem_insert_of_mem (mem_filter.mpr ⟨hw,le⟩)))
    · exact Or.inr (min'_le r w (mem_insert_of_mem (mem_filter.mpr ⟨hw,le⟩)))
  have hn := add_nonneg (mul_nonneg (sub_nonneg.mpr bz) nx)
    (mul_nonneg (sub_nonneg.mpr xb) nz)
  exact (mul_neg_of_pos_of_neg (sub_pos.mpr (xb'.trans bz')) nb).not_ge
    (hn.trans (conc x b z xb' bz' gap))

variable {m : ℕ} {a b c : ℝ}

theorem acOneLe (ab : a < b) (bc : b < c) (σ : Perm (Fin m)) :
    (c-a)*aaOne σ b ≤ (c-b)*aaOne σ a + (b-a)*aaOne σ c := by
  unfold aaOne
  rw [mul_sum, mul_sum, mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun i _ => ?_
  rw [mul_sum, mul_sum, mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun j _ => ?_
  by_cases h : i=j
  · simp [h]
  simp only [ite_eq_right h]
  generalize -Real.log (zAtom σ i j) = t
  rw [mul_max_of_nonneg _ _ (sub_nonneg.mpr (ab.trans bc).le),mul_zero]
  apply max_le
  · have e : (c-a)*(b-t) = (c-b)*(a-t) + (b-a)*(c-t) := by ring
    rw [e]
    exact add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) (sub_nonneg.mpr bc.le))
      (mul_le_mul_of_nonneg_left (le_max_left _ _) (sub_nonneg.mpr ab.le))
  · exact add_nonneg (mul_nonneg (sub_nonneg.mpr bc.le) (le_max_right _ _))
      (mul_nonneg (sub_nonneg.mpr ab.le) (le_max_right _ _))

theorem acOneEq (ab : a < b) (bc : b < c) (σ : Perm (Fin m))
    (no : ∀ i j : Fin m, i ≠ j → -Real.log (zAtom σ i j) ≤ a ∨ c ≤ -Real.log (zAtom σ i j)) :
    (c-a)*aaOne σ b = (c-b)*aaOne σ a + (b-a)*aaOne σ c := by
  unfold aaOne
  rw [mul_sum, mul_sum, mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [mul_sum, mul_sum, mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun j _ => ?_
  by_cases h : i=j
  · simp [h]
  simp only [ite_eq_right h]
  rcases no i j h with lo|hi
  · rw [max_eq_left (sub_nonneg.mpr (lo.trans ab.le)),max_eq_left (sub_nonneg.mpr lo),
      max_eq_left (sub_nonneg.mpr (lo.trans (ab.trans bc).le))]
    ring
  · rw [max_eq_right (sub_nonpos.mpr (bc.le.trans hi)),
      max_eq_right (sub_nonpos.mpr ((ab.trans bc).le.trans hi)),
      max_eq_right (sub_nonpos.mpr hi)]
    ring


def acObsSet (m : ℕ) : Finset ℝ :=
  ((univ : Finset (Fin m × Fin m)).filter fun e => e.1 ≠ e.2).image
    fun e => -Real.log (zAtom 1 e.1 e.2)

theorem acObsMem {y : ℝ} :
    y ∈ acObsSet m ↔ ∃ i j : Fin m, i ≠ j ∧ y = -Real.log (zAtom 1 i j) := by
  constructor
  · intro h
    obtain ⟨⟨i,j⟩, hij, e⟩ := mem_image.mp h
    exact ⟨i,j,(mem_filter.mp hij).2,e.symm⟩
  · rintro ⟨i,j,hij,rfl⟩
    exact mem_image.mpr ⟨(i,j),mem_filter.mpr ⟨mem_univ _,hij⟩,rfl⟩

theorem acConcave (ab : a < b) (bc : b < c)
    (no : ∀ w ∈ acObsSet m, w ≤ a ∨ c ≤ w) :
    (c-b)*aaG m a + (b-a)*aaG m c ≤ (c-a)*aaG m b := by
  have obs := acOneEq ab bc (1 : Perm (Fin m)) (fun i j ne =>
    no _ (acObsMem.mpr ⟨i,j,ne,rfl⟩))
  have null : (c-a)*(∑ σ : Perm (Fin m), aaOne σ b) ≤
      (c-b)*(∑ σ : Perm (Fin m), aaOne σ a) + (b-a)*(∑ σ : Perm (Fin m), aaOne σ c) := by
    rw [mul_sum,mul_sum,mul_sum,← sum_add_distrib]
    exact sum_le_sum fun σ _ => acOneLe ab bc σ
  have q := div_le_div_of_nonneg_right null
    (Nat.cast_nonneg (α:=ℝ) (Fintype.card (Perm (Fin m))))
  unfold aaG
  rw [add_div, mul_div_assoc, mul_div_assoc, mul_div_assoc] at q
  linarith only [obs,q]

/-- Any strict negative dip between positives is witnessed at an observed breakpoint. -/
theorem acValley (ab : a < b) (bc : b < c) (pa : 0 < aaG m a)
    (nb : aaG m b < 0) (pc : 0 < aaG m c) :
    ∃ y ∈ acObsSet m, a < y ∧ y < c ∧ aaG m y < 0 :=
  acAtKnot (acObsSet m) (aaG m) ab bc pa.le nb pc.le (fun _ _ _ => acConcave)

#print axioms acAtKnot
#print axioms acOneLe
#print axioms acOneEq
#print axioms acObsMem
#print axioms acConcave
#print axioms acValley
end Pairing.Work.Growth

