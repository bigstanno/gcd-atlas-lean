import AHHighMean
noncomputable section
namespace Pairing.Work.Growth
open Finset
set_option maxHeartbeats 1600000
variable {p q : ℕ} {a : ℝ}

/-- The total null contribution is at most m² times the interpolated mean. -/
theorem ahHighNull (hp : p.Prime) (hq : q.Prime) (pg : 3 ≤ p)
    (ha : 0 < a) (ua : a ≤ 1/2) :
    let m := 2*(p*q)-1
    let s := acPairs m
    (∑ k ∈ s, aeW a k) * aeAvg s (aeV a) ≤
      (m:ℝ)^2 * (2048*(1+Real.log m)/(m:ℝ)^3)^(2*a) := by
  intro m s
  have hm : 2 ≤ m := by have := Nat.le_mul_of_pos_right p hq.pos; unfold m; omega
  have sp : 0 < (s.card:ℝ) := by rw [aeCard]; exact aePop hm
  have sc : (s.card:ℝ) ≤ (m:ℝ)^2 := by
    rw [aeCard]
    nlinarith [Nat.cast_nonneg (α:=ℝ) m]
  have ma := (ahHighInterpolation hm ha ua).trans
    (Real.rpow_le_rpow (mul_nonneg (ahHighMeanW _ _) (ahHighMeanV _ _))
      (ahHighHalf hp hq hm) (by positivity))
  calc
    _ = (s.card:ℝ) * (aeAvg s (aeW a) * aeAvg s (aeV a)) := by
      unfold aeAvg
      rw [← mul_assoc,mul_div_cancel₀ _ sp.ne']
    _ ≤ _ := mul_le_mul sc ma (mul_nonneg (ahHighMeanW _ _) (ahHighMeanV _ _)) (by positivity)

/-- In the upper strip, raising the denominator m³ to power 2a gives at
least m^(27/10), enough to pay m² for pair count and sqrt m for p. -/
theorem ahHighCompare {x y : ℝ} (hx : 1 ≤ x) (hy : 0 < y)
    (small : y^2 ≤ x) (la : 9/20 ≤ a) (ua : a ≤ 1/2)
    (big : 8192*(1+Real.log x) < x^(1/5:ℝ)) :
    2 * (x^2 * (2048*(1+Real.log x)/x^3)^(2*a)) < 1 / (2*y) := by
  have px : 0 < x := by linarith
  have lg := Real.log_nonneg hx
  have one : 1 ≤ 2048*(1+Real.log x) := by linarith
  have cap : (2048*(1+Real.log x))^(2*a) ≤ 2048*(1+Real.log x) :=
    (Real.rpow_le_rpow_of_exponent_le one (by linarith : 2*a ≤ 1)).trans_eq (Real.rpow_one _)
  have numer : 4 * (2048*(1+Real.log x))^(2*a) < x^(1/5:ℝ) :=
    by linarith only [cap,big]
  have root : y ≤ x^(1/2:ℝ) := by
    rw [← Real.sqrt_eq_rpow]
    exact Real.le_sqrt_of_sq_le small
  have mid : 4 * (2048*(1+Real.log x))^(2*a) * (x^2*y) < (x^3)^(2*a) := by
    calc
      _ < x^(1/5:ℝ) * (x^2*x^(1/2:ℝ)) :=
        mul_lt_mul_of_lt_of_le_of_nonneg_of_pos numer
          (mul_le_mul_of_nonneg_left root (by positivity)) (by positivity) (by positivity)
      _ = x^((1/5:ℝ)+(2+1/2)) := by
        rw [Real.rpow_add px,Real.rpow_add px 2,Real.rpow_two]
      _ ≤ (x^3)^(2*a) := by
        rw [← Real.rpow_natCast_mul px.le]
        apply Real.rpow_le_rpow_of_exponent_le hx
        push_cast
        linarith only [la]
  rw [Real.div_rpow (by positivity) (by positivity)]
  field_simp
  linarith only [mid]

/-- An explicit, finite-size criterion, uniform in both primes and the exponent. -/
theorem ahHighOfLog (hp : p.Prime) (hq : q.Prime) (pg : 3 ≤ p) (le : p ≤ q)
    (la : 9/20 ≤ a) (ua : a ≤ 1/2)
    (big : 8192*(1+Real.log (↑(2*(p*q)-1 : ℕ):ℝ)) < (↑(2*(p*q)-1 : ℕ):ℝ)^(1/5:ℝ)) :
    let n := 2*(p*q)
    let s := acPairs (n-1)
    2 * (∑ k ∈ s, aeW a k) * aeAvg s (aeV a) < ∑ k ∈ s, ahShared n a k * aeV a k := by
  intro n s
  have m : 1 ≤ n-1 := by have := Nat.le_mul_of_pos_right p hq.pos; unfold n; omega
  have sq : p^2 ≤ n-1 := by
    have := Nat.mul_le_mul_left p le
    rw [pow_two]
    unfold n at *
    omega
  have ha : 0 < a := by linarith
  rw [mul_assoc]
  refine (mul_le_mul_of_nonneg_left (ahHighNull hp hq pg ha ua) (by norm_num : (0:ℝ) ≤ 2)).trans_lt ?_
  exact (ahHighCompare (by exact_mod_cast m) (by exact_mod_cast hp.pos : 0 < (p:ℝ))
    (by exact_mod_cast sq) la ua big).trans_le (ahHighWitness pg hq.pos ha ua)

#print axioms ahHighNull
#print axioms ahHighCompare
#print axioms ahHighOfLog
end Pairing.Work.Growth
