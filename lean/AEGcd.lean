import AEBase

noncomputable section
namespace Pairing.Work.Growth
open Finset
set_option maxHeartbeats 800000

private def aeCost (d : ℕ) : ℝ := 1 / ((d:ℝ) * Real.sqrt d)

/-- Telescope d^(-3/2), keeping the first term separate. -/
private theorem aeCostStep {d : ℕ} (hd : 0 < d) :
    aeCost (d+1) ≤ 2 * (1 / Real.sqrt d - 1 / Real.sqrt (↑(d+1 : ℕ) : ℝ)) := by
  let a := Real.sqrt d
  let b := Real.sqrt (↑(d+1 : ℕ) : ℝ)
  have ha : 0 < a := by unfold a; positivity
  have hb : 0 < b := by unfold b; positivity
  have hab : a ≤ b := Real.sqrt_le_sqrt (by norm_cast; omega)
  have qa : a^2 = (d:ℝ) := Real.sq_sqrt (by positivity)
  have qb : b^2 = (↑(d+1 : ℕ) : ℝ) := Real.sq_sqrt (by positivity)
  have eq : (b - a) * (a + b) = 1 := by
    push_cast at qb
    nlinarith only [qa,qb]
  have diff : 1/a - 1/b = 1/(a*b*(a+b)) := by
    field_simp
    nlinarith only [eq]
  change 1 / ((↑(d+1 : ℕ) : ℝ) * b) ≤ 2 * (1/a - 1/b)
  rw [diff,← mul_div_assoc,← qb]
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  have h := mul_le_mul (mul_le_mul_of_nonneg_right hab hb.le)
    (show a+b ≤ 2*b by linarith) (by positivity) (by positivity)
  linarith only [h]

private theorem aeCostSum (m : ℕ) (hm : 1 ≤ m) :
    (∑ k ∈ range m, aeCost (k+1)) ≤ 3 - 2 * (1 / Real.sqrt m) := by
  induction m, hm using Nat.le_induction with
  | base => norm_num [aeCost]
  | succ n hn ih =>
    rw [sum_range_succ]
    linarith only [ih, aeCostStep (d:=n) hn]

/-- Each divisor d contributes on k(k-1) ordered distinct pairs, k = ⌊m/d⌋. -/
private theorem aeCostBound {m d : ℕ} (hd : 0 < d) (dm : d ≤ m) :
    Real.sqrt d * ((↑(m/d : ℕ) : ℝ) * ((↑(m/d : ℕ) : ℝ)-1)) ≤
      aeCost d * ((m:ℝ) * ((m:ℝ)-1)) := by
  let k : ℝ := (m/d : ℕ)
  have hk : 1 ≤ k := by unfold k; exact_mod_cast Nat.div_pos dm hd
  have h : (d:ℝ)*k ≤ m := by unfold k; exact_mod_cast Nat.mul_div_le m d
  have d1 : (1:ℝ) ≤ d := by exact_mod_cast hd
  have h2 : (d:ℝ)*(k-1) ≤ (m:ℝ)-1 := by linarith
  have H := mul_le_mul h h2 (mul_nonneg (Nat.cast_nonneg d) (sub_nonneg.mpr hk))
    (Nat.cast_nonneg m)
  rw [aeCost,div_mul_eq_mul_div,one_mul,le_div_iff₀ (by positivity)]
  refine le_trans (le_of_eq ?_) H
  change Real.sqrt d * (k * (k-1)) * (d * Real.sqrt d) = _
  linear_combination ((d:ℝ) * k * (k-1)) * Real.sq_sqrt (Nat.cast_nonneg d : (0:ℝ) ≤ d)

private def aeWeight (d i j : ℕ) : ℝ :=
  if i = j then 0 else Real.sqrt d * (abHit d i * abHit d j)

private theorem aeWeightSum (m d : ℕ) :
    (∑ i ∈ range m, ∑ j ∈ range m, aeWeight d i j) =
      Real.sqrt d * ((↑(m/d : ℕ) : ℝ) * ((↑(m/d : ℕ) : ℝ)-1)) := by
  have eq (i j : ℕ) : aeWeight d i j =
      Real.sqrt d * (abHit d i * abHit d j) - if i = j then Real.sqrt d * abHit d i else 0 := by
    by_cases e : i = j
    · subst j
      simp only [aeWeight, ite_true, abHit]
      split <;> ring
    · simp [aeWeight,e]
  have di (i : ℕ) (hi : i ∈ range m) :
      (∑ j ∈ range m, if i=j then Real.sqrt d * abHit d i else 0) = Real.sqrt d * abHit d i :=
    sum_ite_eq_of_mem _ i (fun _ => Real.sqrt d * abHit d i) hi
  simp only [eq,sum_sub_distrib]
  rw [sum_congr rfl di]
  simp only [← mul_sum, ← sum_mul, abHits]
  ring

private theorem aeWeightNonneg (d i j : ℕ) : 0 ≤ aeWeight d i j := by
  have hit (k : ℕ) : 0 ≤ abHit d k := by unfold abHit; split <;> norm_num
  unfold aeWeight
  split
  · exact le_rfl
  · exact mul_nonneg (Real.sqrt_nonneg _) (mul_nonneg (hit i) (hit j))

/-- The gcd itself is one of the common divisors. -/
private theorem aeWeightBound {m i : ℕ} (hi : i ∈ range m) (j : ℕ) :
    (if i = j then 0 else Real.exp (abG i j / 2)) ≤
      ∑ k ∈ range m, aeWeight (k+1) i j := by
  split
  · exact sum_nonneg fun k _ => aeWeightNonneg (k+1) i j
  next hij =>
    let g := Nat.gcd (i+1) (j+1)
    have gp : 0 < g := Nat.gcd_pos_of_pos_left (j+1) (Nat.succ_pos i)
    have gi : g ≤ i+1 := Nat.gcd_le_left _ (Nat.succ_pos i)
    have gm : g-1 ∈ range m := mem_range.mpr (by have := mem_range.mp hi; omega)
    refine le_trans ?_ (single_le_sum
      (f := fun k => aeWeight (k+1) i j) (fun k _ => aeWeightNonneg (k+1) i j) gm)
    have hgi : g ∣ i+1 := Nat.gcd_dvd_left _ _
    have hgj : g ∣ j+1 := Nat.gcd_dvd_right _ _
    simp [Nat.sub_add_cancel gp, aeWeight, hij, abHit, hgi, hgj]
    change Real.exp (Real.log g / 2) ≤ Real.sqrt g
    rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos (by positivity)]
    exact le_of_eq (congrArg Real.exp (by ring))

/-- A uniform bound for the off-diagonal square-root gcd moment. -/
theorem aeGcd {m : ℕ} (hm : 2 ≤ m) :
    Study03.total (m:=m) (fun i j => Real.exp (abG i j / 2)) ≤
      3 * ((m:ℝ) * ((m:ℝ)-1)) := by
  refine le_trans (le_of_eq (Study03.bridge (fun i j => Real.exp (abG i j / 2)))) ?_
  unfold Study03.pairs
  calc
    _ ≤ ∑ i ∈ range m, ∑ j ∈ range m, ∑ k ∈ range m, aeWeight (k+1) i j :=
      sum_le_sum fun i hi => sum_le_sum fun j _ => aeWeightBound hi j
    _ = ∑ k ∈ range m, ∑ i ∈ range m, ∑ j ∈ range m, aeWeight (k+1) i j := by
      trans ∑ i ∈ range m, ∑ k ∈ range m, ∑ j ∈ range m, aeWeight (k+1) i j
      · exact sum_congr rfl fun i _ => sum_comm
      · exact sum_comm
    _ ≤ ∑ k ∈ range m, aeCost (k+1) * ((m:ℝ) * ((m:ℝ)-1)) := by
      refine sum_le_sum fun k hk => ?_
      rw [aeWeightSum]
      exact aeCostBound (Nat.succ_pos k) (mem_range.mp hk)
    _ ≤ _ := by
      rw [← sum_mul]
      have hm' : (1:ℝ) ≤ m := by exact_mod_cast (show 1 ≤ m by omega)
      apply mul_le_mul_of_nonneg_right _ (mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr hm'))
      exact le_trans (aeCostSum m (by omega)) (sub_le_self _ (by positivity))

#print axioms aeGcd
end Pairing.Work.Growth
