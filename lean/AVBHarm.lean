import AVBGap

noncomputable section
namespace Pairing.Work.Growth
open Finset Board Filter
open scoped Topology
set_option maxHeartbeats 1800000
variable {q k d h m : ℕ}

/-- Direct telescoping form of the harmonic lower estimate. -/
private theorem avbHarmonic (m : ℕ) :
    Real.log (↑(m+1:ℕ):ℝ) ≤ ∑ i ∈ range m, 1 / (↑(i+1:ℕ):ℝ) := by
  induction m with
  | zero => simp
  | succ m ih =>
    let x := (↑(m+1:ℕ):ℝ)
    have xp : 0 < x := by unfold x; positivity
    have b := Real.log_le_sub_one_of_pos (show 0 < (x+1)/x by positivity)
    rw [Real.log_div (by positivity) xp.ne',show (x+1)/x-1 = 1/x by field_simp; ring] at b
    rw [Nat.cast_succ m.succ,sum_range_succ]
    exact (sub_le_iff_le_add'.mp b).trans (add_le_add_left ih _)

private theorem avbHarmRow {i : ℕ} (hi : i ∈ range m) :
    1 / (↑(i+1:ℕ):ℝ) =
      ∑ d ∈ Icc 1 m, afJ (1/3) d * ((1 / (↑(i+1:ℕ):ℝ)^(5/3:ℝ)) * abHit d i) := by
  have z : (i+1).divisors = (Icc 1 m).filter (fun d => d ∣ i+1) := by
    ext d
    rw [Nat.mem_divisors,mem_filter,mem_Icc]
    exact ⟨fun h => ⟨⟨Nat.pos_of_dvd_of_pos h.1 (Nat.succ_pos _),
      (Nat.le_of_dvd (Nat.succ_pos _) h.1).trans (mem_range.mp hi)⟩,h.1⟩,
      fun h => ⟨h.2,(Nat.succ_pos _).ne'⟩⟩
  have j := afJSum (by norm_num : (0:ℝ) < 1/3) (Nat.succ_pos i)
  rw [z,sum_filter] at j
  calc
    _ = (↑(i+1:ℕ):ℝ)^(2*(1/3:ℝ)) * (1 / (↑(i+1:ℕ):ℝ)^(5/3:ℝ)) := by
      rw [show (5:ℝ)/3=2*(1/3)+1 by ring, Real.rpow_add (by positivity), Real.rpow_one]
      field_simp
    _ = _ := by
      rw [← j,sum_mul]
      refine sum_congr rfl fun d _ => ?_
      by_cases h : d ∣ i+1 <;> simp [abHit,h]

private theorem avbHarmColumn (hd : 0 < d) (m : ℕ) :
    (∑ i ∈ range m, 1 / (↑(i+1:ℕ):ℝ)^(5/3:ℝ) * abHit d i) ≤
      1 / (d:ℝ)^(5/3:ℝ) * avbZ (5/3) := by
  have s := Real.summable_one_div_nat_rpow.mpr (by norm_num : (1:ℝ) < 5/3)
  have h := s.sum_le_tsum (range (m/d+1)) (fun i _ => by positivity)
  rw [sum_range_succ'] at h
  have sm : (∑ i ∈ range (m/d), 1 / (↑(i+1:ℕ):ℝ)^(5/3:ℝ)) ≤ avbZ (5/3) :=
    (le_add_of_nonneg_right (by positivity)).trans h
  rw [abHitSum m d (fun i => 1 / (↑(i+1:ℕ):ℝ)^(5/3:ℝ))]
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left sm
    (by positivity : (0:ℝ) ≤ 1 / (d:ℝ)^(5/3:ℝ)))
  rw [mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [Nat.sub_add_cancel (show 1 ≤ d*(i+1) from Nat.mul_pos hd (by omega)),
    Nat.cast_mul,Real.mul_rpow (by positivity) (by positivity),div_mul_div_comm,one_mul]

theorem avbHarmLower (m : ℕ) :
    Real.log (↑(m+1:ℕ):ℝ) ≤
      (∑ d ∈ Icc 1 m, afJ (1/3) d / (d:ℝ)^(5/3:ℝ)) * avbZ (5/3) := by
  refine (avbHarmonic m).trans ?_
  rw [sum_congr rfl (fun i hi => avbHarmRow hi),sum_comm,sum_mul]
  refine sum_le_sum fun d hd => ?_
  rw [← mul_sum]
  have dp := (mem_Icc.mp hd).1
  exact (mul_le_mul_of_nonneg_left (avbHarmColumn dp m)
    (afJPos (by norm_num : (0:ℝ) < 1/3) dp).le).trans_eq (by ring)

/-- The ordinary mass is strictly below the limiting constant at every
prime q. Its deficit has at least the logarithmic correction shown here. -/
theorem avbLogGap (hq : q.Prime) :
    let n := (↑(6*q:ℕ):ℝ)
    0 < 6 * Real.log n / (n^(1/3:ℝ) * avbZ (5/3)) ∧
    6 * Real.log n / (n^(1/3:ℝ) * avbZ (5/3)) ≤ avbClosed - aufOrdinary q (1/3) := by
  intro n
  have qp := hq.pos
  have np : 1 < n := by unfold n; exact_mod_cast (show 1 < 6*q by omega)
  have lp := Real.log_pos np
  have zp : 0 < avbZ (5/3) := by
    have s := Real.summable_one_div_nat_rpow.mpr (by norm_num : (1:ℝ) < 5/3)
    exact lt_of_lt_of_le (by norm_num : 0 < 1 / ((1:ℕ):ℝ)^(5/3:ℝ))
      (s.le_tsum 1 (fun _ _ => by positivity))
  refine ⟨by positivity,le_trans ?_ (avbFiniteGap hq)⟩
  have h := avbHarmLower (6*q-1)
  rw [Nat.sub_add_cancel (by omega : 1 ≤ 6*q)] at h
  have b := (div_le_iff₀ zp).mpr h
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left b
    (by have := avbNPos qp; positivity : (0:ℝ) ≤ 6 / avbN q))
  unfold avbN n
  ring

#print axioms avbHarmLower
#print axioms avbLogGap
end Pairing.Work.Growth
