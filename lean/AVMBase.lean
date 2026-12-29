import ATMain
noncomputable section
namespace Pairing.Work.Growth
open Finset Board Filter
open scoped Topology
set_option maxHeartbeats 3000000
variable {m n p q : ℕ} {a : ℝ}
open ArithmeticFunction
private def avmPower (a : ℝ) : ArithmeticFunction ℝ :=
  ⟨fun d => if d = 0 then 0 else (d : ℝ) ^ (2*a), by simp⟩

private theorem avmPowerEq {a : ℝ} (ha : 0 < a) (d : ℕ) :
    avmPower a d = (d : ℝ) ^ (2*a) := by
  change (if d = 0 then 0 else (d : ℝ) ^ (2*a)) = _
  split
  · subst d
    rw [Nat.cast_zero, Real.zero_rpow (by positivity : 2*a ≠ 0)]
  · rfl

private theorem avmPowerMult {a : ℝ} (ha : 0 < a) : (avmPower a).IsMultiplicative := by
  constructor
  · rw [avmPowerEq ha, Nat.cast_one, Real.one_rpow]
  · intro m n _
    rw [avmPowerEq ha, avmPowerEq ha, avmPowerEq ha, Nat.cast_mul,
      Real.mul_rpow (by positivity) (by positivity)]

private def avmJordan (a : ℝ) : ArithmeticFunction ℝ :=
  avmPower a * (moebius : ArithmeticFunction ℝ)

private theorem avmJordanMult {a : ℝ} (ha : 0 < a) : (avmJordan a).IsMultiplicative :=
  (avmPowerMult ha).mul isMultiplicative_moebius.intCast

theorem avmJOne {a : ℝ} (ha : 0 < a) : afJ a 1 = 1 := by
  simpa using afJSum ha (by decide : 0 < 1)

theorem avmJPrime {p : ℕ} (hp : p.Prime) {a : ℝ} (ha : 0 < a) :
    afJ a p = (p:ℝ)^(2*a)-1 := by
  have h := afJSum ha hp.pos
  rw [hp.divisors,sum_insert (by simp [hp.ne_one.symm]),sum_singleton,avmJOne ha] at h
  linarith only [h]


theorem avmMul (ha : 0 < a) (h : m.Coprime n) :
    afJ a (m*n) = afJ a m * afJ a n :=
  (avmJordanMult ha).map_mul_of_coprime h

private def avmWeight (a s : ℝ) : ArithmeticFunction ℝ :=
  ⟨fun d => afJ a d / (d:ℝ)^s, by simp [afJ]⟩

theorem avmSplit (ha : 0 < a) (h : m.Coprime n) (s : ℝ) :
    (∑ d ∈ (m*n).divisors, afJ a d / (d:ℝ)^s) =
    (∑ d ∈ m.divisors, afJ a d / (d:ℝ)^s) * ∑ d ∈ n.divisors, afJ a d / (d:ℝ)^s := by
  have mult : (avmWeight a s).IsMultiplicative := by
    constructor
    · change afJ a 1 / ((1:ℕ):ℝ)^s = 1
      simp [avmJOne ha]
    · intro x y hy
      change afJ a (x*y) / ((x*y:ℕ):ℝ)^s = afJ a x / (x:ℝ)^s * (afJ a y / (y:ℝ)^s)
      rw [avmMul ha hy, Nat.cast_mul, Real.mul_rpow (by positivity) (by positivity),div_mul_div_comm]
  have t := (mult.mul isMultiplicative_zeta.natCast).map_mul_of_coprime h
  rw [coe_mul_zeta_apply,coe_mul_zeta_apply,coe_mul_zeta_apply] at t
  exact t

theorem avmSix (ha : 0 < a) :
    ahB 6 a = ((1+(2:ℝ)^(2*a))/2)*((2+(3:ℝ)^(2*a))/3) := by
  have t := avmSplit ha (by decide : Nat.Coprime 2 3) 1
  rw [Nat.prime_two.divisors,Nat.prime_three.divisors] at t
  simp only [Real.rpow_one,sum_insert (by decide : (1:ℕ) ∉ ({2}:Finset ℕ)),
    sum_insert (by decide : (1:ℕ) ∉ ({3}:Finset ℕ)),sum_singleton,
    avmJOne ha,avmJPrime Nat.prime_two ha,avmJPrime Nat.prime_three ha] at t
  unfold ahB
  rw [show 6 = 2*3 by rfl,t]
  push_cast
  ring

theorem avmB (ha : 0 < a) (hq : q.Prime) (big : 6 < q) :
    ahB (6*q) a = ahB 6 a * (1+((q:ℝ)^(2*a)-1)/q) := by
  have h : Nat.Coprime 6 q := (hq.coprime_iff_not_dvd.mpr
    (fun d => big.not_ge (Nat.le_of_dvd (by decide) d))).symm
  have t := avmSplit ha h 1
  rw [hq.divisors, sum_insert (by simp [hq.ne_one.symm]),sum_singleton,
    avmJOne ha,avmJPrime hq ha] at t
  simp only [Real.rpow_one,Nat.cast_one,div_one] at t
  exact t

theorem avmR (ha : 0 < a) :
    (∑ e ∈ (6:ℕ).divisors, anRate e a) =
      (2-1/(2:ℝ)^(2*a))*(2-1/(3:ℝ)^(2*a)) := by
  have t := avmSplit ha (by decide : Nat.Coprime 2 3) (2*a)
  rw [Nat.prime_two.divisors,Nat.prime_three.divisors] at t
  simp only [sum_insert (by decide : (1:ℕ) ∉ ({2}:Finset ℕ)),
    sum_insert (by decide : (1:ℕ) ∉ ({3}:Finset ℕ)),sum_singleton,
    avmJOne ha,avmJPrime Nat.prime_two ha,avmJPrime Nat.prime_three ha] at t
  unfold anRate
  rw [show 6 = 2*3 by rfl,t]
  push_cast
  rw [Real.one_rpow]
  field_simp
  ring

#print axioms avmB
#print axioms avmSix
#print axioms avmR

end Pairing.Work.Growth
