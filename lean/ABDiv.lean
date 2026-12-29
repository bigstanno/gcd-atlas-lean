import ABBase

noncomputable section
namespace Pairing.Work.Growth
open Finset ArithmeticFunction
set_option maxHeartbeats 1000000

/-- The multiples of d among the labels 1,...,m, in zero-based indexing.
    Both sides vanish when d = 0. -/
theorem abHitSum (m d : ℕ) (f : ℕ → ℝ) :
    (∑ i ∈ range m, f i * abHit d i) =
      ∑ k ∈ range (m / d), f (d * (k+1) - 1) := by
  by_cases hd : d = 0
  · simp [hd, abHit]
  have dp := Nat.pos_of_ne_zero hd
  simp only [abHit, mul_ite, mul_one, mul_zero, ← sum_filter]
  symm
  refine sum_bij (fun k _ => d * (k+1) - 1) ?_ ?_ ?_ (by intros; rfl)
  · intro k hk
    have hk' : k + 1 ≤ m / d := mem_range.mp hk
    have hm := (Nat.le_div_iff_mul_le dp).mp hk'
    rw [Nat.mul_comm] at hm
    have hp : 0 < d * (k+1) := Nat.mul_pos dp (Nat.succ_pos k)
    refine mem_filter.mpr ⟨mem_range.mpr (by omega), ?_⟩
    rw [Nat.sub_add_cancel hp]
    exact dvd_mul_right _ _
  · intro k _ l _ h
    have kp : 0 < d * (k+1) := Nat.mul_pos dp (Nat.succ_pos k)
    have lp : 0 < d * (l+1) := Nat.mul_pos dp (Nat.succ_pos l)
    exact Nat.succ.inj (Nat.mul_left_cancel dp (by omega : d * (k+1) = d * (l+1)))
  · intro i hi
    obtain ⟨him, ⟨a, ha⟩⟩ := mem_filter.mp hi
    have im := mem_range.mp him
    cases a with
    | zero => simp at ha
    | succ k =>
      have hk : k + 1 ≤ m / d := by
        rw [Nat.le_div_iff_mul_le dp, Nat.mul_comm, ← ha]
        exact im
      exact ⟨k, mem_range.mpr hk, by rw [← ha]; omega⟩

theorem abHits (m d : ℕ) : (∑ i ∈ range m, abHit d i) = ((m / d : ℕ) : ℝ) := by
  simpa using abHitSum m d (fun _ => 1)

theorem abHitsLog (m d : ℕ) :
    (∑ i ∈ range m, abLog i * abHit d i) =
      ((m / d : ℕ) : ℝ) * Real.log d + abSum (m / d) := by
  rw [abHitSum]
  by_cases hd : d = 0
  · simp [hd, abSum]
  have dp := Nat.pos_of_ne_zero hd
  calc
    _ = ∑ k ∈ range (m / d), (Real.log d + abLog k) := by
      refine sum_congr rfl fun k _ => ?_
      unfold abLog
      rw [Nat.sub_add_cancel (Nat.mul_pos dp (Nat.succ_pos k)), Nat.cast_mul,
          Real.log_mul (by positivity) (by positivity)]
    _ = _ := by rw [sum_add_distrib, sum_const, card_range, nsmul_eq_mul, abSum]

theorem abGExpandTo (m i j : ℕ) (hj : j < m) :
    abG i j = ∑ d ∈ range (m+1), vonMangoldt d * abHit d j * abHit d i := by
  have gp := Nat.gcd_pos_of_pos_left (j+1) (Nat.succ_pos i)
  have he : (Nat.gcd (i+1) (j+1)).divisors =
      (range (m+1)).filter (fun d => d ∣ i + 1 ∧ d ∣ j + 1) := by
    ext d
    rw [Nat.mem_divisors, Nat.dvd_gcd_iff, mem_filter, mem_range]
    constructor
    · rintro ⟨⟨hi, h⟩, _⟩
      have := Nat.le_of_dvd (Nat.succ_pos j) h
      exact ⟨by omega, hi, h⟩
    · exact fun h => ⟨h.2, gp.ne'⟩
  rw [abG, ← vonMangoldt_sum, he, sum_filter]
  refine sum_congr rfl fun d _ => ?_
  by_cases h : d ∣ i+1 <;> by_cases k : d ∣ j+1 <;> simp [abHit, h, k]

theorem abGExpand (i j : ℕ) :
    abG i j = ∑ d ∈ range (j+2), vonMangoldt d * abHit d j * abHit d i :=
  abGExpandTo (j+1) i j (Nat.lt_succ_self j)

theorem abGRowExpand (m i : ℕ) (hi : i < m) :
    abGRow m i =
      ∑ d ∈ range (m+1), vonMangoldt d * ((m / d : ℕ) : ℝ) * abHit d i := by
  calc
    _ = ∑ j ∈ range m, ∑ d ∈ range (m+1), vonMangoldt d * abHit d i * abHit d j := by
      refine sum_congr rfl fun j _ => ?_
      rw [show abG i j = abG j i by simp [abG, Nat.gcd_comm]]
      exact abGExpandTo m j i hi
    _ = _ := by
      rw [sum_comm]
      refine sum_congr rfl fun d _ => ?_
      rw [← mul_sum, abHits, mul_right_comm]

/-- Prime-power weights of all divisors of a single positive integer. -/
theorem abInTotalTo (n m : ℕ) (hm : m < n) :
    (∑ d ∈ range (n+1), vonMangoldt d * abHit d m) =
      Real.log (↑(m+1 : ℕ) : ℝ) := by
  have h := abGExpandTo n m m hm
  rw [abG, Nat.gcd_self] at h
  rw [h]
  refine sum_congr rfl fun d _ => ?_
  by_cases hd : d ∣ m+1 <;> simp [abHit, hd]

theorem abInTotal (m : ℕ) :
    (∑ d ∈ range (m+2), vonMangoldt d * abHit d m) =
      Real.log (↑(m+1 : ℕ) : ℝ) :=
  abInTotalTo (m+1) m (Nat.lt_succ_self m)

theorem abGTotal (m : ℕ) :
    (∑ d ∈ range (m+1), vonMangoldt d * ((m / d : ℕ) : ℝ)) = abSum m := by
  simp_rw [← abHits, mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun i hi => abInTotalTo m i (mem_range.mp hi)

/-- Every multiple of de contributes to both counts, even for d and e
    sharing prime factors. The floor costs at most one occurrence. -/
theorem abHitBound (m d e : ℕ) :
    -(m:ℝ) ≤ abCross m (abHit d) (abHit e) := by
  rw [abCross, abHits, abHits]
  have both : ((m / (d*e) : ℕ) : ℝ) ≤
      ∑ i ∈ range m, abHit d i * abHit e i := by
    rw [← abHits]
    refine sum_le_sum fun i _ => ?_
    by_cases h : d*e ∣ i+1
    · have hd := dvd_trans (dvd_mul_right d e) h
      have he := dvd_trans (dvd_mul_left e d) h
      simp [abHit, h, hd, he]
    · simp only [abHit, ite_eq_right h]
      split_ifs <;> norm_num
  have count : m / d * (m / e) ≤ m * (m / (d*e) + 1) := by
    by_cases he : e = 0
    · simp [he]
    rw [← Nat.div_div_eq_div_mul]
    calc
      _ ≤ e * (m / d / e + 1) * (m / e) :=
        Nat.mul_le_mul_right _ (Nat.lt_mul_div_succ _ (Nat.pos_of_ne_zero he)).le
      _ = e * (m / e) * (m / d / e + 1) := by rw [Nat.mul_right_comm]
      _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_div_le m e)
  have count' : ((m / d : ℕ) : ℝ) * ((m / e : ℕ) : ℝ) ≤
      (m:ℝ) * (((m / (d*e) : ℕ) : ℝ) + 1) := by exact_mod_cast count
  linarith only [count', mul_le_mul_of_nonneg_left both (Nat.cast_nonneg (α := ℝ) m)]

#print axioms abHitSum
#print axioms abHits
#print axioms abHitsLog
#print axioms abGExpandTo
#print axioms abGExpand
#print axioms abGRowExpand
#print axioms abInTotalTo
#print axioms abInTotal
#print axioms abGTotal
#print axioms abHitBound

end Pairing.Work.Growth
