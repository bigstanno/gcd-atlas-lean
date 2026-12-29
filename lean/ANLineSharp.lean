import ANLProgression
noncomputable section
namespace Pairing.Work.Growth
open Finset
set_option maxHeartbeats 1900000
variable {n d : ℕ} {a : ℝ}

/-- Retain only the multiples of de in each component e of the incoming line. -/
private def anlThin (n d : ℕ) (a : ℝ) (i : ℕ) : ℝ :=
  ∑ e ∈ n.divisors, afJ a e * (if d*e ∣ i+1 then ahPower n (2*a) i else 0)

private theorem anlPoint (hn : 4 ≤ n) (hd : 1 ≤ d) (ha : 0 < a) (i : ℕ) :
    anlThin n d a i ≤ ahL n d a (2*a) i ∧
    anlThin n d a i ≤ ((n:ℝ)/d)^(2*a) := by
  by_cases hit : d ∣ i+1
  · obtain ⟨k,hk⟩ := hit
    have kp : 0 < k := Nat.pos_of_ne_zero (by intro eq; rw [eq,mul_zero] at hk; omega)
    have gp := Nat.gcd_pos_of_pos_left n kp
    have ds : (Nat.gcd k n).divisors = n.divisors.filter (fun e => d*e ∣ i+1) := by
      ext e
      rw [Nat.mem_divisors,Nat.dvd_gcd_iff,mem_filter,Nat.mem_divisors,hk,
        Nat.mul_dvd_mul_iff_left hd]
      have np : n ≠ 0 := by omega
      simp only [gp.ne',np,ne_eq,not_false_eq_true,and_true]
      tauto
    have eq : anlThin n d a i = ahPower n (2*a) i * (Nat.gcd k n : ℝ)^(2*a) := by
      rw [anlThin,← afJSum ha gp,ds,mul_sum,sum_filter]
      simp only [mul_ite,mul_zero,mul_comm (ahPower n (2*a) i)]
    rw [eq]
    have ip : 0 < (i:ℝ)+1 := by positivity
    have gr : (Nat.gcd k n : ℝ) ≤ k := by exact_mod_cast Nat.gcd_le_left n kp
    constructor
    · have gd : Nat.gcd k n ∣ Nat.gcd (i+1) n := by
        rw [hk]
        exact Nat.dvd_gcd (dvd_trans (Nat.gcd_dvd_left k n) (dvd_mul_left _ _))
          (Nat.gcd_dvd_right k n)
      rw [ahL,ite_eq_left (show d ∣ i+1 from ⟨k,hk⟩)]
      refine mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) ?_
        (by positivity)) (by unfold ahPower; positivity)
      exact_mod_cast Nat.le_of_dvd (Nat.gcd_pos_of_pos_left n (Nat.succ_pos i)) gd
    · unfold ahPower
      rw [← Real.mul_rpow (by positivity) (by positivity)]
      refine Real.rpow_le_rpow (by positivity) ?_ (by positivity)
      have dp : (0:ℝ) < d := by exact_mod_cast hd
      have h : (i:ℝ)+1 = (d:ℝ)*k := by exact_mod_cast hk
      rw [div_mul_eq_mul_div,div_le_div_iff₀ ip dp,h]
      linarith only [mul_le_mul_of_nonneg_left gr (show 0 ≤ (n:ℝ)*d by positivity)]
  · have no (e : ℕ) : ¬ d*e ∣ i+1 := fun h => hit (dvd_trans (dvd_mul_right _ _) h)
    simp only [anlThin,ahL,no,hit,ite_false,mul_zero,sum_const_zero]
    exact ⟨le_rfl,by positivity⟩

private theorem anlWhole (hn : 4 ≤ n) (hd : 1 ≤ d) (ha : 0 < a) (au : 2*a < 1) :
    (n:ℝ)*ahB n a - (∑ e ∈ n.divisors, anRate e a)*(n:ℝ)^(2*a)*(d:ℝ)^(1-2*a) ≤
      (d:ℝ)*(1-2*a) * (∑ i ∈ range (n-1), anlThin n d a i) := by
  unfold ahB anlThin
  rw [sum_comm]
  simp only [← mul_sum]
  rw [mul_sum, sum_mul, sum_mul, ← sum_sub_distrib,mul_sum]
  refine sum_le_sum fun e he => anlEach hn hd ?_ ha au
  exact Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp he).1 (by omega)

private theorem anlDelete (hn : 4 ≤ n) (hd : 1 ≤ d) (ha : 0 < a) (j : ℕ) :
    (∑ i ∈ range (n-1), anlThin n d a i) - ((n:ℝ)/d)^(2*a) ≤
      ∑ i ∈ range (n-1), if i=j then (0:ℝ) else ahL n d a (2*a) i := by
  have h : ∑ i ∈ range (n-1), anlThin n d a i ≤
      ∑ i ∈ range (n-1), ((if i=j then ((n:ℝ)/d)^(2*a) else 0) +
        (if i=j then 0 else ahL n d a (2*a) i)) := by
    refine sum_le_sum fun i _ => ?_
    by_cases h : i = j
    · simpa only [ite_eq_left h,add_zero] using (anlPoint hn hd ha i).2
    · simpa only [ite_eq_right h,zero_add] using (anlPoint hn hd ha i).1
  rw [sum_add_distrib,sum_ite_eq'] at h
  split at h
  · linarith only [h]
  · linarith only [h,show 0 ≤ ((n:ℝ)/d)^(2*a) by positivity]

/-- Charge each arithmetic progression at its Jordan rate. Deleting one
label after aggregation costs at most one copy of the maximal weight. -/
theorem anLineSharp {n d : ℕ} (hn : 4 ≤ n) (hd : 1 ≤ d) {a : ℝ} (ha : 0 < a)
    (au : 2*a < 1) (j : ℕ) :
    (n:ℝ)*ahB n a - ((∑ e ∈ n.divisors, anRate e a)+(1-2*a))*(n:ℝ)^(2*a)*(d:ℝ)^(1-2*a) ≤
      (d:ℝ)*(1-2*a) * (∑ i ∈ range (n-1), if i=j then (0:ℝ) else ahL n d a (2*a) i) := by
  have dp : (0:ℝ) < d := by exact_mod_cast hd
  have cost : (d:ℝ)*((n:ℝ)/d)^(2*a) = (n:ℝ)^(2*a) * (d:ℝ)^(1-2*a) := by
    rw [Real.div_rpow (by positivity) dp.le,Real.rpow_sub dp,Real.rpow_one]
    ring
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (anlDelete hn hd ha j)
    (mul_nonneg dp.le (sub_nonneg.mpr au.le)))
  linarith only [anlWhole hn hd ha au,congrArg (fun t => (1-2*a)*t) cost]

#print axioms anLineSharp
end Pairing.Work.Growth
