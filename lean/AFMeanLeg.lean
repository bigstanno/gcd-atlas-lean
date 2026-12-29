import AFMean
import ZMass
import ZHarmonic

noncomputable section
namespace Pairing.Work.Growth
open Finset

/-- Repeated primes give only five divisor terms. Otherwise the larger prime
is at least five, which decreases the four terms whose denominators involve it. -/
theorem afMass {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (pg : 3 ≤ p) (le : p ≤ q) :
    Study03.massV (2*(p*q)) ≤ 5/2 := by
  have h1 := (zHAnti (by decide : 2 ≤ 3) pg).trans zH3
  have h2 := (zHAnti (by decide : 2 ≤ 6) (show 6 ≤ 2*p by omega)).trans zH6
  rcases eq_or_lt_of_le le with rfl | lt
  · have t : 9 ≤ p*p := Nat.mul_le_mul pg pg
    have h3 := (zHAnti (by decide : 2 ≤ 7) (show 7 ≤ p*p by omega)).trans zH7
    have h4 := (zHAnti (by decide : 2 ≤ 14) (show 14 ≤ 2*(p*p) by omega)).trans zH14
    linarith only [zMassSquare hp pg,zH2,h1,h2,h3,h4]
  · have q5 : 5 ≤ q := by
      have ne : q ≠ 4 := fun h => (by decide : ¬ Nat.Prime 4) (h ▸ hq)
      omega
    have t : 15 ≤ p*q := Nat.mul_le_mul pg q5
    have h3 := (zHAnti (by decide : 2 ≤ 5) q5).trans zH5
    have h4 := (zHAnti (by decide : 2 ≤ 10) (show 10 ≤ 2*q by omega)).trans zH10
    have h5 := (zHAnti (by decide : 2 ≤ 14) (show 14 ≤ p*q by omega)).trans zH14
    have h6 := (zHAnti (by decide : 2 ≤ 26) (show 26 ≤ 2*(p*q) by omega)).trans zH26
    linarith only [zMass hp hq pg le,zH2,h1,h2,h3,h4,h5,h6]

theorem afLegSharp {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (pg : 3 ≤ p) (le : p ≤ q) :
    let m := 2*(p*q)-1
    (∑ i : Fin m, Arrival.kernel 1 i m) ≤ 5/2 := by
  intro m
  rw [Fin.sum_univ_eq_sum_range (fun i => Arrival.kernel 1 i m)]
  exact afMass hp hq pg le

theorem afLeg {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (pg : 3 ≤ p) (le : p ≤ q) :
    let m := 2*(p*q)-1
    (∑ i : Fin m, Arrival.kernel 1 i m) ≤ 3 :=
  (afLegSharp hp hq pg le).trans (by norm_num)

#print axioms afLegSharp
#print axioms afLeg
end Pairing.Work.Growth
