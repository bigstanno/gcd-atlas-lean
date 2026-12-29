import ZEdgeRoot

noncomputable section
namespace Pairing.Work.Growth
open Board Finset
set_option maxHeartbeats 600000

/-- For a common divisor d, record the reciprocal square root of each
    reduced coordinate. Nonmultiples contribute zero. -/
private def zeFactor (d i : ℕ) : ℝ :=
  if d ∣ i+1 then (Real.sqrt (↑((i+1)/d : ℕ) : ℝ))⁻¹ else 0

private theorem zePos (d i : ℕ) : 0 ≤ zeFactor d i := by
  unfold zeFactor
  split <;> positivity

private theorem zeSum (m d : ℕ) (hd : 0 < d) :
    ∑ i ∈ range m, zeFactor d i =
      ∑ u ∈ range (m/d), (Real.sqrt ((u:ℝ)+1))⁻¹ := by
  unfold zeFactor
  rw [← sum_filter]
  symm
  apply sum_bij (fun u _ => d*(u+1)-1)
  · intro u hu
    have low : 0 < d*(u+1) := Nat.mul_pos hd (Nat.succ_pos u)
    have high : d*(u+1) ≤ m := by
      rw [mul_comm]
      exact (Nat.le_div_iff_mul_le hd).mp (mem_range.mp hu)
    exact mem_filter.mpr ⟨mem_range.mpr (by omega), by
      rw [Nat.sub_add_cancel low]
      exact dvd_mul_right _ _⟩
  · intro u _ v _ h
    have pu : 0 < d*(u+1) := Nat.mul_pos hd (Nat.succ_pos u)
    have pv : 0 < d*(v+1) := Nat.mul_pos hd (Nat.succ_pos v)
    have e : d*(u+1) = d*(v+1) := by
      rw [← Nat.sub_add_cancel pu,← Nat.sub_add_cancel pv,h]
    exact Nat.succ.inj (Nat.eq_of_mul_eq_mul_left hd e)
  · intro i hi
    obtain ⟨im,⟨v,hv⟩⟩ := mem_filter.mp hi
    have pv : 0 < v := by
      by_contra! h
      rw [show v = 0 by omega,mul_zero] at hv
      omega
    have small : v ≤ m/d := (Nat.le_div_iff_mul_le hd).mpr (by
      rw [mul_comm,← hv]
      exact mem_range.mp im)
    exact ⟨v-1,mem_range.mpr (by omega),by rw [Nat.sub_add_cancel pv, ← hv, Nat.add_sub_cancel]⟩
  · intro u _
    rw [Nat.sub_add_cancel (Nat.mul_pos hd (Nat.succ_pos u)),Nat.mul_div_cancel_left _ hd,
      Nat.cast_succ]

private theorem zeAtGcd (i j : ℕ) :
    Arrival.kernel (1/2) i j =
      zeFactor ((i+1).gcd (j+1)) i * zeFactor ((i+1).gcd (j+1)) j := by
  let d := (i+1).gcd (j+1)
  have hd : 0 < d := Nat.gcd_pos_of_pos_left _ (Nat.succ_pos _)
  have di : d ∣ i+1 := Nat.gcd_dvd_left _ _
  have dj : d ∣ j+1 := Nat.gcd_dvd_right _ _
  have cast (a : ℕ) (dv : d ∣ a+1) :
      (d:ℝ) * ↑((a+1)/d : ℕ) = Arrival.size a := by
    rw [← Nat.cast_mul, Nat.mul_div_cancel' dv, Arrival.castSize]
  have e : (d:ℝ)^2 / (Arrival.size i * Arrival.size j) =
      ((↑((i+1)/d : ℕ) : ℝ) * ↑((j+1)/d : ℕ))⁻¹ := by
    rw [← cast i di,← cast j dj]
    rw [show (d:ℝ) * ↑((i+1)/d : ℕ) * ((d:ℝ) * ↑((j+1)/d : ℕ)) =
      (d:ℝ)^2 * (↑((i+1)/d : ℕ) * ↑((j+1)/d : ℕ)) by ring]
    rw [div_mul_eq_div_div,div_self (by positivity),one_div]
  rw [Halves.power, Study03.kernelValue, ← Real.sqrt_eq_rpow]
  change Real.sqrt ((d:ℝ)^2 / (Arrival.size i * Arrival.size j)) = zeFactor d i * zeFactor d j
  rw [e, Real.sqrt_inv, Real.sqrt_mul (by positivity), mul_inv, zeFactor,zeFactor,
    ite_eq_left di, ite_eq_left dj]

private theorem zeBlock (m d : ℕ) (hd : 0 < d) :
    (∑ i ∈ range m, ∑ j ∈ range m, zeFactor d i * zeFactor d j) ≤ 4 * (m:ℝ) * (d:ℝ)⁻¹ := by
  simp only [← Finset.mul_sum]
  rw [← Finset.sum_mul, ← sq]
  have pos : 0 ≤ ∑ i ∈ range m, zeFactor d i := sum_nonneg fun _ _ => zePos _ _
  have root := (zeSum m d hd).trans_le (zRootSum _)
  refine (pow_le_pow_left₀ pos root 2).trans ?_
  rw [mul_pow, Real.sq_sqrt (by positivity),show (2:ℝ)^2 = 4 by norm_num, mul_assoc, ← div_eq_mul_inv]
  exact mul_le_mul_of_nonneg_left Nat.cast_div_le (by norm_num)

/-- Sum over old ordered edges. Each pair is charged to its gcd, then
    nonnegativity allows all common divisors in the upper bound. -/
theorem zEdgeHalfBound {m : ℕ} (hm : 2 ≤ m) :
    Study03.total (m:=m) (fun i j => Arrival.kernel (1/2) i j) ≤
      4 * (m:ℝ) * (1+Real.log m) := by
  rw [Study03.bridge (Arrival.kernel (1/2)),Study03.pairs]
  calc
    _ ≤ ∑ i ∈ range m, ∑ j ∈ range m, ∑ d ∈ range m,
        zeFactor (d+1) i * zeFactor (d+1) j := by
      refine sum_le_sum fun i hi => sum_le_sum fun j _ => ?_
      let g := (i+1).gcd (j+1)
      have pos (d : ℕ) (_ : d ∈ range m) :
          0 ≤ zeFactor (d+1) i * zeFactor (d+1) j := mul_nonneg (zePos _ _) (zePos _ _)
      split
      · exact sum_nonneg pos
      · have gp : 0 < g := Nat.gcd_pos_of_pos_left _ (Nat.succ_pos _)
        have gl : g ≤ i+1 := Nat.le_of_dvd (Nat.succ_pos i) (Nat.gcd_dvd_left _ _)
        have mem : g-1 ∈ range m := mem_range.mpr (by have := mem_range.mp hi; omega)
        have h := single_le_sum pos mem
        rw [Nat.sub_add_cancel gp] at h
        rw [zeAtGcd]
        exact h
    _ = ∑ i ∈ range m, ∑ d ∈ range m, ∑ j ∈ range m,
        zeFactor (d+1) i * zeFactor (d+1) j := sum_congr rfl fun _ _ => sum_comm
    _ ≤ ∑ d ∈ range m, 4 * (m:ℝ) * ((d:ℝ)+1)⁻¹ := by
      rw [sum_comm]
      exact sum_le_sum fun d _ => by simpa using zeBlock m (d+1) (Nat.succ_pos _)
    _ ≤ 4 * (m:ℝ) * (1+Real.log m) := by
      rw [← mul_sum]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      simpa only [Study03.logB,Atlas.harmonic,Atlas.powN,Real.rpow_neg_one] using
        Study03.harmonicUpper (show 1 ≤ m by omega)

#print axioms zEdgeHalfBound
end Pairing.Work.Growth
