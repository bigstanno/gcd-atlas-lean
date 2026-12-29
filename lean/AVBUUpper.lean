import AVBUTerm
import AOTail
noncomputable section
namespace Pairing.Work.Growth
open Finset Board Filter
open scoped Topology
set_option maxHeartbeats 1800000
variable {q k d h m : ℕ}

variable {n : ℕ}

private theorem aubStep {u v : ℝ} (pu : 0 < u) (pv : 0 < v) (h : v^3-u^3 = 1) :
    1/v^4 ≤ 3/u-3/v := by
  have r : 0 ≤ (v-u)^2*(3*v^2 + 2*u*v + u^2) := by positivity
  have le : u ≤ 3*v^4-3*u*v^3 := by
    calc
      u = u*(v^3-u^3) := by rw [h,mul_one]
      _ ≤ _ := by linarith only [r]
  field_simp
  linarith only [le]

private theorem aubCube {x : ℝ} (hx : 0 < x) : (x^(1/3:ℝ))^3 = x := by
  rw [← Real.rpow_mul_natCast hx.le,show (1:ℝ)/3 * (↑(3:ℕ):ℝ) = 1 by norm_num,
    Real.rpow_one]


private theorem avbuTailInd (hn : 1 ≤ n) (h : n ≤ m) :
    (∑ d ∈ range (m+1), avbuL d) ≤
      (∑ d ∈ range n, avbuL d) + 1296/(n:ℝ)^(1/3:ℝ) - 972/(m:ℝ)^(1/3:ℝ) := by
  induction m, h using Nat.le_induction with
  | base =>
    have b := avbuLBound n
    have p : (1:ℝ) ≤ n := by exact_mod_cast hn
    have z := Real.rpow_le_rpow_of_exponent_le p (by norm_num : (1:ℝ)/3 ≤ 4/3)
    have t := b.trans (mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_left (by norm_num) (by positivity) z) (by norm_num))
    rw [sum_range_succ]
    simp only [div_eq_mul_inv] at t ⊢
    linarith only [t]
  | succ m hm ih =>
    have mp : (0:ℝ) < m := by exact_mod_cast (show 0 < m by omega)
    have np : 0 < (↑(m+1:ℕ):ℝ) := by positivity
    have gap : ((↑(m+1:ℕ):ℝ)^(1/3:ℝ))^3 - ((m:ℝ)^(1/3:ℝ))^3 = 1 := by
      rw [aubCube np,aubCube mp,Nat.cast_succ]; ring
    have b := aubStep (by positivity) (by positivity) gap
    rw [← Real.rpow_mul_natCast np.le,show (1:ℝ)/3 * (↑(4:ℕ):ℝ) = 4/3 by norm_num] at b
    have t := (avbuLBound (m+1)).trans (mul_le_mul_of_nonneg_left b (by norm_num))
    rw [sum_range_succ]
    simp only [div_eq_mul_inv] at t ih ⊢
    linarith only [t,ih]

theorem avbuTail (hn : 1 ≤ n) :
    avbClosed ≤ (∑ d ∈ range n, avbuL d) + 1296/(n:ℝ)^(1/3:ℝ) := by
  rw [← avbExact]
  have h : Tendsto (fun m => ∑ d ∈ range m, avbuL d) atTop (𝓝 avbLimit) :=
    avbSummable.hasSum.tendsto_sum_nat
  refine le_of_tendsto h ((eventually_gt_atTop n).mono fun m hm => ?_)
  obtain ⟨r,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show m ≠ 0 by omega)
  exact (avbuTailInd hn (show n ≤ r by omega)).trans (sub_le_self _ (by positivity))

private theorem avbuHead (hq : q.Prime) :
    (∑ d ∈ range (6*q), avbuL d) - aufOrdinary q (1/3) ≤
      (4644 / avbN q) * (1 + Real.log (↑(6*q:ℕ):ℝ)) := by
  have p := hq.pos
  have eq : range (6*q) = insert 0 (Icc 1 (6*q-1)) := by
    ext d
    rw [mem_range,mem_insert,mem_Icc]
    omega
  rw [eq,sum_insert (by simp),show avbuL 0 = 0 by simp [avbuL],zero_add,
    avbExpansion hq,tsum_eq_sum (s:=Icc 1 (6*q-1)) (fun _ hd => avbTermOutside hd),
    ← sum_sub_distrib]
  refine (sum_le_sum fun _ hd => avbuTerm (mem_Icc.mp hd).1 (mem_Icc.mp hd).2).trans ?_
  rw [← mul_sum]
  have := avbNPos p
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact (aoHarmonic (show 1 ≤ 6*q-1 by omega)).trans (add_le_add le_rfl
    (Real.log_le_log (by exact_mod_cast (show 0 < 6*q-1 by omega))
      (by exact_mod_cast Nat.sub_le (6*q) 1)))

/-- An explicit upper bound matching the logarithmic lower bound in order. -/
theorem avbuUpper (hq : q.Prime) :
    let n := (↑(6*q:ℕ):ℝ)
    avbClosed - aufOrdinary q (1/3) ≤
      (4644 * (1 + Real.log n) + 1296) / n^(1/3:ℝ) := by
  intro n
  have := hq.pos
  have h := avbuHead hq
  unfold avbN at h
  have r := avbuTail (show 1 ≤ 6*q by omega)
  unfold n
  simp only [div_eq_mul_inv] at r h ⊢
  linarith only [r,h]

#print axioms avbuTail
#print axioms avbuUpper
end Pairing.Work.Growth
