import AFMarginal
import AFQTangent
noncomputable section
namespace Pairing.Work.Growth
open Finset
set_option maxHeartbeats 2200000
variable {p q m : ℕ} {a : ℝ}

theorem afSelPos (a : ℝ) (q i : ℕ) : 0 ≤ afSel a q i := by
  unfold afSel
  have := Arrival.sizePos i
  split <;> positivity

theorem afSelIndex (hq : 0 < q) (a : ℝ) (i : ℕ) :
    afSel a q (afIndex q i) = ((Arrival.size (afIndex q i))^a)⁻¹ := by
  rw [afSel,ite_eq_left (by rw [afIndexEq hq]; exact dvd_mul_left _ _)]

theorem afSelAnti (hq : 0 < q) (ha : 0 < a) {i j : ℕ} (ij : i < j) :
    afSel a q (afIndex q j) ≤ afSel a q (afIndex q i) := by
  rw [afSelIndex hq,afSelIndex hq]
  have s := Arrival.sizePos (afIndex q i)
  apply (inv_le_inv₀ (Real.rpow_pos_of_pos (Arrival.sizePos _) a) (Real.rpow_pos_of_pos s a)).mpr
  apply Real.rpow_le_rpow s.le _ ha.le
  unfold Arrival.size
  have h := Nat.mul_le_mul_right q ij.le
  unfold afIndex
  exact_mod_cast (show i*q+(q-1)+1 ≤ j*q+(q-1)+1 by omega)

theorem afRow (hp : p.Prime) (pg : 3 ≤ p) (hq : 0 < q) (ha : 0 < a) :
    let m := 2*(p*q)-1
    0 ≤ ∑ i : Fin m, afSel a q i * ((∑ j : Fin m, afSel a q j) - afSel a q i) *
      (afCostBoundQ p - afCost p (i.val/q)) := by
  intro m
  let s := afSel a q
  let S := ∑ j ∈ range m, s j
  let w (i : ℕ) := s (afIndex q i) * (S - s (afIndex q i))
  have sp (i : ℕ) := afSelPos a q i
  have mem (i : ℕ) (hi : i < 2*p-1) : afIndex q i ∈ range m :=
    mem_range.mpr ((afIndexLt hq).mpr hi)
  have wn (i : ℕ) (hi : i < 2*p-1) : 0 ≤ w i := by
    exact mul_nonneg (sp _) (sub_nonneg.mpr (single_le_sum (f:=s) (fun j _ => sp j) (mem i hi)))
  have wa (i j : ℕ) (ij : i < j) (hj : j < 2*p-1) : w j ≤ w i := by
    have ne : afIndex q i ≠ afIndex q j := by
      intro e
      exact ij.ne ((afIndexDiv hq i).symm.trans ((congrArg (· / q) e).trans (afIndexDiv hq j)))
    have h : s (afIndex q i) + s (afIndex q j) ≤ S := by
      have sub : ({afIndex q i, afIndex q j} : Finset ℕ) ⊆ range m := by
        intro k hk
        rcases mem_insert.mp hk with rfl|h
        · exact mem i (ij.trans hj)
        · rw [mem_singleton.mp h]; exact mem j hj
      have l := sum_le_sum_of_subset_of_nonneg (f:=s) sub (fun k _ _ => sp k)
      rwa [sum_pair ne] at l
    have ht : s (afIndex q j) ≤ s (afIndex q i) := afSelAnti hq ha ij
    unfold w
    linarith only [mul_nonneg (sub_nonneg.mpr ht) (sub_nonneg.mpr h)]
  let f (i : ℕ) := s i * (S - s i) * (afCostBoundQ p - afCost p (i/q))
  have eq : (∑ i ∈ range m, f i) =
      ∑ i ∈ (range m).filter (fun i => q ∣ i+1), f i := by
    rw [sum_filter]
    refine sum_congr rfl fun i _ => ?_
    by_cases d : q ∣ i+1
    · rw [ite_eq_left d]
    · simp [d,f,s,afSel]
  rw [Fin.sum_univ_eq_sum_range (fun j => afSel a q j)]
  rw [Fin.sum_univ_eq_sum_range f,eq,← afReindex hq]
  simp only [f,afIndexDiv hq]
  exact afWeight hp pg w wn wa

#print axioms afRow
end Pairing.Work.Growth
