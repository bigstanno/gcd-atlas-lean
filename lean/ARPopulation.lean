import ARHarm

noncomputable section
namespace Pairing.Work.Growth
open Finset
set_option maxHeartbeats 1400000

/-- The sum on an arithmetic progression is a rescaled harmonic prefix. -/
theorem arLine (n e : ℕ) (he : 1 ≤ e) (s : ℝ) :
    ahLine n e s = ((n:ℝ)/e)^s * arH ((n-1)/e) s := by
  have eq (i : ℕ) : (if e ∣ i+1 then ahPower n s i else 0) = ahPower n s i * abHit e i := by
    simp [abHit]
  unfold ahLine arH
  simp only [eq]
  rw [abHitSum,mul_sum]
  refine sum_congr rfl fun k _ => ?_
  have kp := Nat.mul_pos he (Nat.succ_pos k)
  rw [ahPower, ← Nat.cast_add_one, Nat.sub_add_cancel kp, Nat.cast_mul, Nat.cast_add_one,
    ahPower, Nat.cast_one, ← Real.mul_rpow (by positivity) (by positivity)]
  congr 1
  rw [← div_div,div_eq_mul_one_div _ ((k:ℝ)+1)]

private theorem arPopPoint {n : ℕ} (hn : 4 ≤ n) {a : ℝ} (ha : 0 < a) (i : ℕ) :
    ahL n 1 a a i = ∑ e ∈ n.divisors,
      afJ a e * (if e ∣ i+1 then ahPower n a i else 0) := by
  have gp := Nat.gcd_pos_of_pos_left n (Nat.succ_pos i)
  have ds : (Nat.gcd (i+1) n).divisors = n.divisors.filter (fun e => e ∣ i+1) := by
    ext e
    rw [Nat.mem_divisors, Nat.dvd_gcd_iff, mem_filter, Nat.mem_divisors]
    have np : n ≠ 0 := by omega
    simp only [gp.ne',np,ne_eq,not_false_eq_true,and_true]
    tauto
  rw [ahL, ite_eq_left (one_dvd _), ← afJSum ha gp, ds, mul_sum, sum_filter]
  simp only [mul_ite, mul_zero, mul_comm (ahPower n a i)]

/-- The first moment needs one harmonic sum for each divisor, including
the zero-length prefix at e = n. -/
theorem arPopSum {n : ℕ} (hn : 4 ≤ n) {a : ℝ} (ha : 0 < a) :
    (∑ i ∈ range (n-1), ahL n 1 a a i) =
      ∑ e ∈ n.divisors, afJ a e * (((n:ℝ)/e)^a * arH ((n-1)/e) a) := by
  simp only [arPopPoint hn ha]
  rw [sum_comm]
  refine sum_congr rfl fun e he => ?_
  have ep := Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp he).1 (show 0 < n by omega)
  rw [← mul_sum,← arLine n e ep a]
  rfl

/-- The diagonal correction to the ordered off-diagonal sum is precisely
the same first moment with exponent doubled. -/
theorem arPopV {n : ℕ} (hn : 4 ≤ n) (a : ℝ) :
    ahV n a * ahPop n = (∑ i ∈ range (n-1), ahL n 1 a a i)^2 -
      (∑ i ∈ range (n-1), ahL n 1 (2*a) (2*a) i) := by
  have diag : ahQ n (ahL n 1 a a) = (∑ i ∈ range (n-1), ahL n 1 a a i)^2 -
      ∑ i ∈ range (n-1), (ahL n 1 a a i)^2 :=
    (Study03.cross_eq (n-1) (ahL n 1 a a)).symm
  rw [ahV,div_mul_cancel₀ _ (ahPopPos hn).ne',diag]
  congr 1
  refine sum_congr rfl fun i _ => ?_
  simp only [ahL, one_dvd, ite_true, ahPower, mul_pow]
  rw [← Real.rpow_mul_natCast (by positivity),← Real.rpow_mul_natCast (by positivity)]
  push_cast
  rw [mul_comm a 2, mul_comm (2*a) 2]

#print axioms arLine
#print axioms arPopSum
#print axioms arPopV
end Pairing.Work.Growth
