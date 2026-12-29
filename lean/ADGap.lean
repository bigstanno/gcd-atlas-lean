import ACSecond

noncomputable section
namespace Pairing.Work.Growth
open Equiv Finset
set_option maxHeartbeats 2400000

variable {m : ℕ}

private theorem adEdgeEq (i j : ℕ) :
    aaDen i j * (Nat.gcd (i+1) (j+1))^2 = (i+1)*(j+1) := by
  apply Nat.div_mul_cancel
  rw [sq]
  exact Nat.mul_dvd_mul (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right _ _)

private theorem adEdgeLarge {i j : ℕ} (hne : i ≠ j) : 2 ≤ aaDen i j := by
  have hi := Nat.gcd_le_left (j+1) (Nat.succ_pos i)
  have hj := Nat.gcd_le_right (i+1) (Nat.succ_pos j)
  have hg := Nat.gcd_pos_of_pos_left (j+1) (Nat.succ_pos i)
  have small : (Nat.gcd (i+1) (j+1))^2 < (i+1)*(j+1) := by
    rw [sq]
    rcases lt_or_gt_of_ne hne with h|h
    · have v : Nat.gcd (i+1) (j+1) < j+1 := hi.trans_lt (Nat.succ_lt_succ h)
      exact (Nat.mul_lt_mul_of_pos_left v hg).trans_le (Nat.mul_le_mul_right _ hi)
    · have v : Nat.gcd (i+1) (j+1) < i+1 := hj.trans_lt (Nat.succ_lt_succ h)
      exact (Nat.mul_lt_mul_of_pos_right v hg).trans_le (Nat.mul_le_mul_left _ hj)
  by_contra! h
  have cmp := Nat.mul_le_mul_right (Nat.gcd (i+1) (j+1)^2) (show aaDen i j ≤ 1 by omega)
  rw [adEdgeEq, one_mul] at cmp
  exact small.not_ge cmp

private theorem adKernelEq (i j : ℕ) :
    Arrival.kernel 1 i j = (aaDen i j : ℝ)⁻¹ := by
  have eq : (aaDen i j : ℝ) * (Nat.gcd (i+1) (j+1) : ℝ)^2 =
      (↑(i+1 : ℕ) : ℝ) * ↑(j+1 : ℕ) := by
    exact_mod_cast adEdgeEq i j
  have pos := Nat.gcd_pos_of_pos_left (j+1) (Nat.succ_pos i)
  rw [Study03.kernelValue,← Arrival.castSize,← Arrival.castSize,← eq,
    mul_comm (aaDen i j : ℝ),← div_div,div_self (by positivity),one_div]

private def adHinge (t : ℕ) (i j k l : Fin m) : ℝ :=
  max (Real.log ((t:ℝ)^2 / (acDen m i j k l:ℝ))) 0

private theorem adHingeEq {t : ℕ} (ht : 0 < t) (σ : Perm (Fin m)) :
    aaOne σ (Real.log ((t:ℝ)^2)) =
      Study03.total (fun i j => adHinge t i j (σ i) (σ j)) := by
  unfold aaOne Study03.total Study03.off
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  have hp := acDenPos m i j (σ i) (σ j)
  dsimp only [adHinge]
  rw [acAtomLog,Real.log_div (by positivity) (by positivity)]

private theorem adStrict (hm : 2 ≤ m) {f g : Fin m → Fin m → ℝ}
    (lt : ∀ i j, i ≠ j → f i j < g i j) :
    Study03.total f < Study03.total g := by
  let i : Fin m := ⟨0,by omega⟩
  let j : Fin m := ⟨1,by omega⟩
  have ne : i ≠ j := by simp [i,j]
  have h (a b : Fin m) : Study03.off f a b ≤ Study03.off g a b := by
    by_cases e : a=b
    · simp [Study03.off,e]
    · simpa only [Study03.off,ite_eq_right e] using (lt a b e).le
  unfold Study03.total
  apply sum_lt_sum (fun a _ => sum_le_sum fun b _ => h a b)
  refine ⟨i,mem_univ _,?_⟩
  apply sum_lt_sum (fun b _ => h i b)
  refine ⟨j,mem_univ _,?_⟩
  simpa only [Study03.off,ite_eq_right ne] using lt i j ne

private theorem adCost (m : ℕ) (C : ℝ) :
    Study03.total (m:=m) (fun i j => C * Arrival.kernel 1 i j) =
      C * Arrival.edges 1 m := by
  rw [Study03.edges_eq,← Study03.bridge]
  unfold Study03.total
  rw [mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun j _ => ?_
  by_cases h : i = j <;> simp [Study03.off,h]

/-- A strict bound per edge denominator passes through the exact shuffle average. -/
theorem adGap {m t : ℕ} {L : ℝ} (hm : 2 ≤ m) (ht : 0 < t) (lo : 0 ≤ L)
    (obs : 2*L ≤ Study03.total (m:=m) (fun i j =>
      max (Real.log ((t:ℝ)^2 / (acDen m i j i j:ℝ))) 0))
    (null : ∀ a : ℕ, 2 ≤ a → Study03.total (m:=m) (fun i j =>
      max (Real.log (((t:ℝ)^2 / a) / ((aaDen i m : ℝ) * aaDen j m))) 0)
        < (((m:ℝ)-1) * L) / a) : 0 < aaG m (Real.log ((t:ℝ)^2)) := by
  have h : (2:ℝ) ≤ m := by exact_mod_cast hm
  have mp : 0 < (m:ℝ) := by linarith
  have mp' : 0 < (m:ℝ)-1 := by linarith
  have bound : Study03.total (m:=m) (fun i j => Study03.total (adHinge t i j)) <
      ((m:ℝ)-1) * L * Arrival.edges 1 m := by
    rw [← adCost]
    refine adStrict hm (fun i j ne => ?_)
    have e : i.val ≠ j.val := fun eq => ne (Fin.ext eq)
    rw [adKernelEq,← div_eq_mul_inv]
    unfold adHinge
    simpa only [acDen,Nat.cast_mul,div_div] using null (aaDen i j) (adEdgeLarge e)
  unfold aaG
  simp_rw [adHingeEq ht]
  rw [zPairTable hm (adHinge t),sub_pos]
  refine lt_of_lt_of_le ?_ obs
  rw [div_lt_iff₀ (by positivity)]
  apply lt_of_lt_of_le bound
  have hu := (div_le_iff₀ mp).mp (Study03.mean_upper m)
  apply le_trans (mul_le_mul_of_nonneg_left hu (by positivity))
  exact le_of_eq (by ring)

#print axioms adGap
end Pairing.Work.Growth
