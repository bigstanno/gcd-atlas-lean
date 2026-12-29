import ZCutTable

noncomputable section
namespace Pairing.Work.Growth
open Equiv Finset
set_option maxHeartbeats 3000000
set_option maxRecDepth 14000

/-- Sum of first-power hinges in the coordinate x = -t. -/
def aaOne {m : ℕ} (σ : Perm (Fin m)) (x : ℝ) :=
  ∑ i, ∑ j, if i=j then (0:ℝ) else max (x - (-Real.log (zAtom σ i j))) 0

def aaG (m : ℕ) (x : ℝ) :=
  aaOne (1 : Perm (Fin m)) x -
    (∑ σ : Perm (Fin m), aaOne σ x) / Fintype.card (Perm (Fin m))

variable {m : ℕ}

private def aaRaw (σ : Perm (Fin m)) (x : ℝ) :=
  ∑ i, ∑ j, if i=j then (0:ℝ) else x - (-Real.log (zAtom σ i j))

/-- The sum before truncation separates into an old-edge contribution
    and a sum over all pairs of legs. Permuting the legs preserves the sum. -/
private theorem aaSeparate (σ : Perm (Fin m)) (x : ℝ) :
    aaRaw σ x =
      Study03.total (m:=m) (fun i j => x + Real.log (Arrival.kernel 1 i j)) +
      Study03.total (m:=m) (fun i j =>
        Real.log (Arrival.kernel 1 i m * Arrival.kernel 1 j m)) := by
  rw [← Study03.reindex (fun i j => Real.log
    (Arrival.kernel 1 i m * Arrival.kernel 1 j m)) σ]
  unfold aaRaw Study03.total
  rw [← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [← sum_add_distrib]
  refine sum_congr rfl fun j _ => ?_
  by_cases h : i = j
  · simp [Study03.off,h]
  · simp only [Study03.off,ite_eq_right h,ite_eq_right (σ.injective.ne h),sub_neg_eq_add]
    rw [zAtom, Real.log_mul (Study03.kn _ _).ne' (mul_pos (Study03.kn _ _) (Study03.kn _ _)).ne',
      add_assoc]

private theorem aaRowLe (σ : Perm (Fin m)) (x : ℝ) (i j : Fin m) :
    (if i=j then (0:ℝ) else x - (-Real.log (zAtom σ i j))) ≤
      (if i=j then (0:ℝ) else max (x - (-Real.log (zAtom σ i j))) 0) := by
  split
  · exact le_rfl
  · exact le_max_left _ _

private theorem aaRawLe (σ : Perm (Fin m)) (x : ℝ) : aaRaw σ x ≤ aaOne σ x :=
  sum_le_sum fun i _ => sum_le_sum fun j _ => aaRowLe σ x i j

private theorem aaRawLt {σ : Perm (Fin m)} {i j : Fin m} {x : ℝ}
    (ne : i ≠ j) (below : x < -Real.log (zAtom σ i j)) : aaRaw σ x < aaOne σ x := by
  unfold aaRaw aaOne
  apply sum_lt_sum (fun a _ => sum_le_sum fun b _ => aaRowLe σ x a b)
  refine ⟨i,mem_univ _,?_⟩
  apply sum_lt_sum (fun b _ => aaRowLe σ x i b)
  refine ⟨j,mem_univ _,?_⟩
  simp only [ite_eq_right ne]
  exact (sub_neg.mpr below).trans_le (le_max_right _ _)

private theorem aaRawEq {x : ℝ}
    (above : ∀ a b : Fin m, a ≠ b → -Real.log (zAtom 1 a b) ≤ x) :
    aaOne (1 : Perm (Fin m)) x = aaRaw (1 : Perm (Fin m)) x := by
  unfold aaOne aaRaw
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  by_cases e : i = j
  · simp [e]
  · simp only [ite_eq_right e,max_eq_left (sub_nonneg.mpr (above i j e))]

/-- If any shuffled triangle has smaller weight than every observed triangle,
    the linear hinge gap is strictly negative at the last observed breakpoint
    and nonpositive thereafter. No assumption on the number of vertices is
    required beyond the given pair of distinct indices. -/
theorem aaRight {σ : Perm (Fin m)} {i j : Fin m} (ne : i ≠ j)
    (extreme : ∀ a b : Fin m, a ≠ b → zAtom σ i j < zAtom 1 a b) :
    ∃ x : ℝ, aaG m x < 0 ∧ ∀ y : ℝ, x ≤ y → aaG m y ≤ 0 := by
  let P := (univ : Finset (Fin m × Fin m)).filter (fun e => e.1 ≠ e.2)
  have has : P.Nonempty := ⟨(i,j),mem_filter.mpr ⟨mem_univ _,ne⟩⟩
  obtain ⟨e,he,low⟩ := exists_min_image P (fun e => zAtom 1 e.1 e.2) has
  let x := -Real.log (zAtom 1 e.1 e.2)
  have above (a b : Fin m) (h : a ≠ b) : -Real.log (zAtom 1 a b) ≤ x :=
    neg_le_neg (Real.log_le_log (zAtomPos _ _ _) (low (a,b) (mem_filter.mpr ⟨mem_univ _,h⟩)))
  have below : x < -Real.log (zAtom σ i j) :=
    neg_lt_neg (Real.log_lt_log (zAtomPos σ i j) (extreme _ _ (mem_filter.mp he).2))
  have agree (y : ℝ) (hy : x ≤ y) (τ : Perm (Fin m)) :
      aaOne (1 : Perm (Fin m)) y = aaRaw τ y := by
    rw [aaRawEq (fun a b h => (above a b h).trans hy),aaSeparate,aaSeparate]
  have row (y : ℝ) (hy : x ≤ y) (τ : Perm (Fin m)) :
      aaOne (1 : Perm (Fin m)) y ≤ aaOne τ y :=
    (agree y hy τ).trans_le (aaRawLe τ y)
  have cp : 0 < (Fintype.card (Perm (Fin m)) : ℝ) := by positivity
  have const (y : ℝ) :
      aaOne (1 : Perm (Fin m)) y * Fintype.card (Perm (Fin m)) =
        ∑ _τ : Perm (Fin m), aaOne (1 : Perm (Fin m)) y := by
    rw [sum_const,card_univ,nsmul_eq_mul,mul_comm]
  refine ⟨x,?_,?_⟩
  · apply sub_neg.mpr
    rw [lt_div_iff₀ cp,const]
    exact sum_lt_sum (fun τ _ => row x le_rfl τ)
      ⟨σ,mem_univ _,(agree x le_rfl σ).trans_lt (aaRawLt ne below)⟩
  · intro y hy
    apply sub_nonpos.mpr
    rw [le_div_iff₀ cp,const]
    exact sum_le_sum fun τ _ => row y hy τ

#print axioms aaRight
end Pairing.Work.Growth
