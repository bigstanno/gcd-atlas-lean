import ARLocal
noncomputable section
namespace Pairing.Work.Growth
set_option maxHeartbeats 1200000
variable {p q k : ℕ}

/-- All factors of 2q drop out of the step gcd. The entire obstruction is p. -/
theorem arStepGcd (hp : p.Prime) (q : ℕ) :
    Nat.gcd (2*q+1) (2*(p*q)) = if p ∣ 2*q+1 then p else 1 := by
  have co : Nat.Coprime (2*q) (2*q+1) := by
    exact Nat.dvd_one.mp ((Nat.dvd_add_right (Nat.gcd_dvd_left _ _)).mp
      (Nat.gcd_dvd_right _ _))
  rw [show 2*(p*q) = p*(2*q) by ring,
    Nat.Coprime.gcd_mul_right_cancel_right p co]
  split
  · exact Nat.gcd_eq_right ‹p ∣ 2*q+1›
  · exact (hp.coprime_iff_not_dvd.mpr ‹¬p ∣ 2*q+1›).symm.gcd_eq_one

theorem arStepPrimeTo (hp : p.Prime) (nd : ¬p ∣ 2*q+1) :
    Nat.gcd (2*q+1) (2*(p*q)) = 1 := by
  rw [arStepGcd hp,ite_eq_right nd]

/-- On the full range of the step all remaining common factors are parity. -/
theorem arStepParity (hp : p.Prime) (hq : q.Prime) (le : p ≤ q)
    (nd : ¬p ∣ 2*q+1) (kp : 1 ≤ k) (ku : k ≤ p-1) :
    Nat.gcd ((2*q+1)*k) (2*(p*q)) = Nat.gcd k 2 := by
  have np := Nat.not_dvd_of_pos_of_lt kp (show k < p by omega)
  have nq := Nat.not_dvd_of_pos_of_lt kp (show k < q by omega)
  rw [anGcd 1 (arStepPrimeTo hp nd),one_mul,
    Nat.Coprime.gcd_mul_right_cancel_right 2
      ((hp.coprime_iff_not_dvd.mpr np).mul_left (hq.coprime_iff_not_dvd.mpr nq))]

/-- On the twin-prime line the only exceptional step is at (5,7). -/
theorem arTwinExact (hp : p.Prime) (twin : q = p+2) :
    Nat.gcd (2*q+1) (2*(p*q)) = if p = 5 then 5 else 1 := by
  have h : p ∣ 2*q+1 ↔ p = 5 := by
    rw [show 2*q+1 = 2*p+5 by omega,Nat.dvd_add_right (dvd_mul_left p 2)]
    exact Nat.prime_dvd_prime_iff_eq hp (by decide)
  rw [arStepGcd hp]
  by_cases h5 : p = 5
  · rw [ite_eq_left (h.mpr h5),ite_eq_left h5,h5]
  · rw [ite_eq_right (mt h.mp h5),ite_eq_right h5]

theorem arTwinGcd (hp : p.Prime) (pg : 5 < p) (twin : q = p+2) :
    Nat.gcd (2*q+1) (2*(p*q)) = 1 := by
  rw [arTwinExact hp twin,ite_eq_right (by omega)]

theorem arTwinParity (hp : p.Prime) (hq : q.Prime) (pg : 5 < p)
    (twin : q = p+2) (kp : 1 ≤ k) (ku : k ≤ p-1) :
    Nat.gcd ((2*q+1)*k) (2*(p*q)) = Nat.gcd k 2 := by
  apply arStepParity hp hq (by omega) _ kp ku
  intro h
  have g := arTwinGcd hp pg twin
  rw [arStepGcd hp,ite_eq_left h] at g
  omega

theorem arTwinSmall : Nat.gcd 11 30 = 1 ∧ Nat.gcd 15 70 = 5 := by decide

#print axioms arStepGcd
#print axioms arStepParity
#print axioms arTwinExact
#print axioms arTwinGcd
#print axioms arTwinParity
#print axioms arTwinSmall
end Pairing.Work.Growth
