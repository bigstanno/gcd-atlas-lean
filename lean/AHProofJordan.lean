import AFFinal

noncomputable section
namespace Pairing.Work.Growth
open Finset

/-- At a=15/16 the positive prime power is the eighth root of p^15. -/
private def ahPower (p : ℕ) : ℝ := (p:ℝ) ^ (2 * (15/16:ℝ))

private theorem ahPowerEq (p : ℕ) : ahPower p ^ 8 = (p:ℝ)^15 := by
  unfold ahPower
  rw [← Real.rpow_mul_natCast (by positivity),
    show 2 * (15/16:ℝ) * (↑(8:ℕ):ℝ) = (↑(15:ℕ):ℝ) by norm_num,
    Real.rpow_natCast]

theorem ahUnit : afJ (15/16) 1 = 1 := by
  simpa using afJSum (by norm_num : (0:ℝ)<15/16) (by decide : 0<1)

private theorem ahPrime {p : ℕ} (hp : p.Prime) :
    afJ (15/16) p = ahPower p - 1 := by
  have h := afJSum (by norm_num : (0:ℝ)<15/16) hp.pos
  rw [Nat.Prime.divisors hp,sum_insert (by simp [hp.ne_one.symm]),sum_singleton,ahUnit] at h
  unfold ahPower
  linarith only [h]

private theorem ahJLow {p : ℕ} (hp : p.Prime) {x : ℝ}
    (h : (x+1)^8 < (p:ℝ)^15) : x < afJ (15/16) p := by
  rw [ahPrime hp]
  by_contra! bad
  have t := pow_le_pow_left₀ (show 0 ≤ ahPower p by unfold ahPower; positivity)
    (show ahPower p ≤ x+1 by linarith only [bad]) 8
  rw [ahPowerEq] at t
  exact h.not_ge t

theorem ahJ2 : afJ (15/16) 2 < 2669/1000 := by
  rw [ahPrime Nat.prime_two]
  by_contra! bad
  have t := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 3669/1000)
    (show 3669/1000 ≤ ahPower 2 by linarith only [bad]) 8
  rw [ahPowerEq] at t
  norm_num at t

theorem ahJ5 : 19444/1000 < afJ (15/16) 5 :=
  ahJLow (by decide) (by norm_num)

theorem ahJ7 : 37420/1000 < afJ (15/16) 7 :=
  ahJLow (by decide) (by norm_num)

theorem ahJ11 : 88662/1000 < afJ (15/16) 11 :=
  ahJLow (by decide) (by norm_num)

#print axioms ahUnit
#print axioms ahJ2
#print axioms ahJ5
#print axioms ahJ7
#print axioms ahJ11
end Pairing.Work.Growth
