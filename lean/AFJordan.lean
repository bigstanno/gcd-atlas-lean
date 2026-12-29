import AEBase
import Mathlib.NumberTheory.ArithmeticFunction.Moebius

noncomputable section
namespace Pairing.Work.Growth
open Finset ArithmeticFunction

private def afPower (a : ℝ) : ArithmeticFunction ℝ :=
  ⟨fun d => if d = 0 then 0 else (d : ℝ) ^ (2*a), by simp⟩

private theorem afPowerEq {a : ℝ} (ha : 0 < a) (d : ℕ) :
    afPower a d = (d : ℝ) ^ (2*a) := by
  change (if d = 0 then 0 else (d : ℝ) ^ (2*a)) = _
  split
  · subst d
    rw [Nat.cast_zero, Real.zero_rpow (by positivity : 2*a ≠ 0)]
  · rfl

private theorem afPowerMult {a : ℝ} (ha : 0 < a) : (afPower a).IsMultiplicative := by
  constructor
  · rw [afPowerEq ha, Nat.cast_one, Real.one_rpow]
  · intro m n _
    rw [afPowerEq ha, afPowerEq ha, afPowerEq ha, Nat.cast_mul,
      Real.mul_rpow (by positivity) (by positivity)]

private def afJordan (a : ℝ) : ArithmeticFunction ℝ :=
  afPower a * (moebius : ArithmeticFunction ℝ)

private theorem afJordanMult {a : ℝ} (ha : 0 < a) : (afJordan a).IsMultiplicative :=
  (afPowerMult ha).mul isMultiplicative_moebius.intCast

/-- The real-exponent Jordan function J_(2a), by Möbius inversion. -/
def afJ (a : ℝ) (d : ℕ) : ℝ := afJordan a d

/-- Summing J_(2a) over divisors reconstructs the power exactly. -/
theorem afJSum {a : ℝ} (ha : 0 < a) {d : ℕ} (hd : 0 < d) :
    (∑ t ∈ d.divisors, afJ a t) = (d : ℝ) ^ (2*a) := by
  change (∑ t ∈ d.divisors, afJordan a t) = _
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hd.ne'
  rw [← coe_mul_zeta_apply, afJordan, mul_assoc, coe_moebius_mul_coe_zeta, mul_one,
    afPowerEq ha]

private theorem afPrimeSum {a : ℝ} (ha : 0 < a) {p : ℕ} (hp : p.Prime) (k : ℕ) :
    (∑ t ∈ range (k+1), afJ a (p^t)) = ((p^k : ℕ) : ℝ) ^ (2*a) := by
  rw [← afJSum ha (pow_pos hp.pos k), Nat.divisors_prime_pow hp, sum_map]
  rfl

/-- On a prime power the Jordan weight is a successive difference. -/
private theorem afPrimePos {a : ℝ} (ha : 0 < a) {p : ℕ} (hp : p.Prime) (k : ℕ) :
    0 < afJ a (p^k) := by
  cases k with
  | zero =>
    rw [pow_zero, afJ, (afJordanMult ha).1]
    exact one_pos
  | succ k =>
    have h := afPrimeSum ha hp (k+1)
    rw [sum_range_succ, afPrimeSum ha hp k] at h
    have hlt : ((p^k : ℕ) : ℝ) ^ (2*a) < ((p^(k+1) : ℕ) : ℝ) ^ (2*a) :=
      Real.rpow_lt_rpow (by positivity)
        (by exact_mod_cast Nat.pow_lt_pow_right hp.one_lt (Nat.lt_succ_self k)) (by positivity)
    linarith only [h,hlt]

/-- Strict positivity at every positive integer, by multiplicativity. -/
theorem afJPos {a : ℝ} (ha : 0 < a) {d : ℕ} (hd : 0 < d) :
    0 < afJ a d := by
  rw [afJ, (afJordanMult ha).multiplicative_factorization _ hd.ne', Finsupp.prod,
    Nat.support_factorization]
  exact prod_pos fun p hp => afPrimePos ha (Nat.prime_of_mem_primeFactors hp) _

#print axioms afJSum
#print axioms afJPos
end Pairing.Work.Growth
