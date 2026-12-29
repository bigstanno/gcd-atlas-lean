import ACValley

noncomputable section
namespace Pairing.Work.Growth
open Equiv Finset
set_option maxHeartbeats 1200000
set_option maxRecDepth 10000

variable {m : ℕ}

-- Local versions of the private linear-sum identities of AALinear.
private def acbRaw (σ : Perm (Fin m)) (x : ℝ) :=
  ∑ i, ∑ j, if i=j then (0:ℝ) else x - (-Real.log (zAtom σ i j))

/-- The sum before truncation separates into an old-edge contribution
    and a sum over all pairs of legs. Permuting the legs preserves the sum. -/
private theorem acbSeparate (σ : Perm (Fin m)) (x : ℝ) :
    acbRaw σ x =
      Study03.total (m:=m) (fun i j => x + Real.log (Arrival.kernel 1 i j)) +
      Study03.total (m:=m) (fun i j =>
        Real.log (Arrival.kernel 1 i m * Arrival.kernel 1 j m)) := by
  rw [← Study03.reindex (fun i j => Real.log
    (Arrival.kernel 1 i m * Arrival.kernel 1 j m)) σ]
  unfold acbRaw Study03.total
  rw [← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [← sum_add_distrib]
  refine sum_congr rfl fun j _ => ?_
  by_cases h : i = j
  · simp [Study03.off,h]
  · simp only [Study03.off,ite_eq_right h,ite_eq_right (σ.injective.ne h),sub_neg_eq_add]
    rw [zAtom, Real.log_mul (Study03.kn _ _).ne' (mul_pos (Study03.kn _ _) (Study03.kn _ _)).ne',
      add_assoc]

private theorem acbRowLe (σ : Perm (Fin m)) (x : ℝ) (i j : Fin m) :
    (if i=j then (0:ℝ) else x - (-Real.log (zAtom σ i j))) ≤
      (if i=j then (0:ℝ) else max (x - (-Real.log (zAtom σ i j))) 0) := by
  split
  · exact le_rfl
  · exact le_max_left _ _

private theorem acbRawLe (σ : Perm (Fin m)) (x : ℝ) : acbRaw σ x ≤ aaOne σ x :=
  sum_le_sum fun i _ => sum_le_sum fun j _ => acbRowLe σ x i j

private theorem acbRawEq {x : ℝ}
    (above : ∀ a b : Fin m, a ≠ b → -Real.log (zAtom 1 a b) ≤ x) :
    aaOne (1 : Perm (Fin m)) x = acbRaw (1 : Perm (Fin m)) x := by
  unfold aaOne acbRaw
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  by_cases e : i = j
  · simp [e]
  · simp only [ite_eq_right e,max_eq_left (sub_nonneg.mpr (above i j e))]


private theorem acbMax {x : ℝ}
    (dom : ∀ σ : Perm (Fin m), aaOne (1 : Perm (Fin m)) x ≤ aaOne σ x) :
    aaG m x ≤ 0 := by
  unfold aaG
  refine sub_nonpos.mpr ((le_div_iff₀ (by positivity : 0 < (Fintype.card (Perm (Fin m)):ℝ))).mpr ?_)
  have h := sum_le_sum (s:=univ) (fun σ _ => dom σ)
  rw [sum_const,card_univ,nsmul_eq_mul,mul_comm] at h
  exact h

/-- A positive point lies strictly between two observed knots. This implication
also holds if m is small enough that there are no distinct pairs. -/
theorem acInside {x : ℝ} (h : 0 < aaG m x) :
    (∃ y ∈ acObsSet m, y < x) ∧ (∃ y ∈ acObsSet m, x < y) := by
  constructor
  · by_contra! no
    apply h.not_ge
    apply acbMax
    intro σ
    unfold aaOne
    refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
    by_cases e : i = j
    · simp [e]
    have lo := no _ (acObsMem.mpr ⟨i,j,e,rfl⟩)
    simp only [ite_eq_right e, max_eq_right (sub_nonpos.mpr lo)]
    exact le_max_right _ _
  · by_contra! no
    apply h.not_ge
    apply acbMax
    intro σ
    have high (i j : Fin m) (e : i ≠ j) : -Real.log (zAtom 1 i j) ≤ x :=
      no _ (acObsMem.mpr ⟨i,j,e,rfl⟩)
    rw [acbRawEq high]
    exact le_trans (le_of_eq (by rw [acbSeparate,acbSeparate])) (acbRawLe σ x)

#print axioms acInside
end Pairing.Work.Growth

