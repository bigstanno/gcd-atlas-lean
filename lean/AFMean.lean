import AEScore
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Algebra.Order.Chebyshev

noncomputable section
namespace Pairing.Work.Growth
open Finset
variable {m : ℕ}

private theorem afJensen {ι : Type} {s : Finset ι} (hs : s.Nonempty) {X : ι → ℝ}
    (hx : ∀ i ∈ s, 0 < X i) {a : ℝ} (ha : 0 < a) (ua : a ≤ 1) :
    aeAvg s (fun i => X i ^ a) ≤ (aeAvg s X) ^ a := by
  let c := aeAvg s X
  have hc : 0 < c := div_pos (sum_pos hx hs) (Nat.cast_pos.mpr (card_pos.mpr hs))
  have h (i) (hi : i ∈ s) : c ^ (1-a) * X i ^ a ≤ a * X i + (1-a)*c := by
    have t := convexOn_exp.2 (Set.mem_univ (Real.log (X i))) (Set.mem_univ (Real.log c))
      ha.le (sub_nonneg.mpr ua) (by ring)
    rw [Real.rpow_def_of_pos hc,Real.rpow_def_of_pos (hx i hi),← Real.exp_add,
      add_comm,mul_comm (Real.log c),mul_comm (Real.log (X i))]
    simpa only [smul_eq_mul,Real.exp_log (hx i hi),Real.exp_log hc] using t
  apply le_of_mul_le_mul_left _ (Real.rpow_pos_of_pos hc (1-a))
  change _ ≤ c^(1-a) * c^a
  rw [← Real.rpow_add hc,sub_add_cancel,Real.rpow_one,← aeScale]
  refine (aeMono (g := fun i => a * X i + (1-a)*c) h).trans ?_
  rw [aeAdd,aeScale,aeConst hs]
  unfold c
  exact le_of_eq (by ring)

/-- Removing the diagonal decreases the mean product of two independent draws. -/
theorem afOff (hm : 2 ≤ m) (f : Fin m → ℝ) :
    aeAvg (acPairs m) (fun k => f k.1 * f k.2) ≤ ((∑ i, f i) / (m:ℝ)) ^ 2 := by
  have off (i j : Fin m) : Study03.off (fun i j => f i * f j) i j =
      f i * f j - (if i=j then f i ^ 2 else 0) := by
    by_cases h : i=j <;> simp [Study03.off,h,sq]
  have t : Study03.total (fun i j => f i * f j) = (∑ i, f i)^2 - ∑ i, f i^2 := by
    simp only [Study03.total,off,sum_sub_distrib,sum_ite_eq,mem_univ,ite_true,
      ← mul_sum,← sum_mul]
    ring
  have cs : (∑ i, f i)^2 ≤ (m:ℝ) * ∑ i, f i^2 := by
    simpa using (sq_sum_le_card_mul_sum_sq (s := univ) (f := f))
  have mp : (0:ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  rw [aeTotal (fun i j => f i * f j),t,div_le_iff₀ (aePop hm)]
  field_simp
  linarith only [cs]

/-- For exponents through one, the mean product of the two incident weights
is at most the square of the first-power mean, raised to that exponent. -/
theorem afMean (hm : 2 ≤ m) {a : ℝ} (ha : 0 < a) (ua : a ≤ 1) :
    aeAvg (acPairs m) (aeV a) ≤
      (((∑ i : Fin m, Arrival.kernel 1 i m) / (m:ℝ)) ^ 2) ^ a := by
  have h (k : Fin m × Fin m) : 0 < aeV 1 k :=
    mul_pos (Study03.kn k.1 m) (Study03.kn k.2 m)
  have eq : (aeV (m:=m) a) = fun k => (aeV 1 k) ^ a := by
    funext k
    rw [aeV,aeV,Halves.power a,Halves.power a,
      Real.mul_rpow (Study03.kn k.1 m).le (Study03.kn k.2 m).le]
  rw [eq]
  refine (afJensen (aeNE hm) (X := aeV 1) (fun i _ => h i) ha ua).trans ?_
  have lo : 0 ≤ aeAvg (acPairs m) (aeV 1) :=
    div_nonneg (sum_nonneg fun i _ => (h i).le) (by positivity)
  exact Real.rpow_le_rpow lo (afOff hm (fun i => Arrival.kernel 1 i m)) ha.le

#print axioms afMean
end Pairing.Work.Growth
