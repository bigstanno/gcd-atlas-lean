import AFMeanLeg
noncomputable section
namespace Pairing.Work.Growth
open Finset
set_option maxHeartbeats 1600000

private theorem afQ18 : Study03.massV 18 < 8/5 := by
  norm_num [Study03.massV, Study03.V, sum_range_succ, Study03.kernelValue, Arrival.size]

private theorem afQSquare {p : ℕ} (hp : p.Prime) (pg : 5 ≤ p) :
    Study03.massV (2*(p*p)) ≤ 3/2 := by
  have t : 25 ≤ p*p := Nat.mul_le_mul pg pg
  have h1 := (zHAnti (by decide : 2 ≤ 5) pg).trans zH5
  have h2 := (zHAnti (by decide : 2 ≤ 10) (show 10 ≤ 2*p by omega)).trans zH10
  have h3 := (zHAnti (by decide : 2 ≤ 22) (show 22 ≤ p*p by omega)).trans zH22
  have h4 := (zHAnti (by decide : 2 ≤ 33) (show 33 ≤ 2*(p*p) by omega)).trans zH33
  linarith only [zMassSquare hp (by omega), zH2, h1, h2, h3, h4]

private theorem afQBig {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (pg : 11 ≤ p) (le : p ≤ q) :
    Study03.massV (2*(p*q)) ≤ 3/2 := by
  have t : 121 ≤ p*q := Nat.mul_le_mul pg (pg.trans le)
  have h1 := (zHAnti (by decide : 2 ≤ 11) pg).trans zH11
  have h2 := (zHAnti (by decide : 2 ≤ 22) (show 22 ≤ 2*p by omega)).trans zH22
  have h3 := (zHAnti (by decide : 2 ≤ 11) (pg.trans le)).trans zH11
  have h4 := (zHAnti (by decide : 2 ≤ 22) (show 22 ≤ 2*q by omega)).trans zH22
  have h5 := (zHAnti (by decide : 2 ≤ 121) t).trans zH121
  have h6 := (zHAnti (by decide : 2 ≤ 242) (show 242 ≤ 2*(p*q) by omega)).trans zH242
  linarith only [zMass hp hq (by omega) le, zH2, h1, h2, h3, h4, h5, h6]

private theorem afQDistinct {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (pg : 5 ≤ p) (gap : p+2 ≤ q) :
    Study03.massV (2*(p*q)) ≤ 2 := by
  have qg : 7 ≤ q := by omega
  have t : 35 ≤ p*q := Nat.mul_le_mul pg qg
  have h1 := (zHAnti (by decide : 2 ≤ 5) pg).trans zH5
  have h2 := (zHAnti (by decide : 2 ≤ 10) (show 10 ≤ 2*p by omega)).trans zH10
  have h3 := (zHAnti (by decide : 2 ≤ 7) qg).trans zH7
  have h4 := (zHAnti (by decide : 2 ≤ 14) (show 14 ≤ 2*q by omega)).trans zH14
  have h5 := (zHAnti (by decide : 2 ≤ 33) (show 33 ≤ p*q by omega)).trans zH33
  have h6 := (zHAnti (by decide : 2 ≤ 66) (show 66 ≤ 2*(p*q) by omega)).trans zH66
  linarith only [zMass hp hq (by omega) (by omega), zH2, h1, h2, h3, h4, h5, h6]

/-- Ordered primes p ≤ q, with the unnormalized mass on the old vertices.
Only p=q=3 needs an exact evaluation. -/
theorem afQMass {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (pg : 3 ≤ p) (le : p ≤ q) :
    let m := 2*(p*q)-1
    (∑ i : Fin m, Arrival.kernel 1 i m) * (2*(p:ℝ)*((5*(p:ℝ)-1)/8)) < (m:ℝ) := by
  intro m
  rw [Fin.sum_univ_eq_sum_range (fun i => Arrival.kernel 1 i m)]
  change Study03.massV (2*(p*q)) * (2*(p:ℝ)*((5*(p:ℝ)-1)/8)) < ((2*(p*q)-1 : ℕ):ℝ)
  have pq : 9 ≤ p*q := Nat.mul_le_mul pg (pg.trans le)
  rw [Nat.cast_sub (by omega : 1 ≤ 2*(p*q))]
  push_cast
  have p3 : (3:ℝ) ≤ p := by exact_mod_cast pg
  have ord : (p:ℝ) ≤ q := by exact_mod_cast le
  have c : 0 ≤ 2*(p:ℝ)*((5*(p:ℝ)-1)/8) :=
    mul_nonneg (by positivity) (by linarith)
  have sufficesSmall (h : Study03.massV (2*(p*q)) ≤ 3/2) :
      Study03.massV (2*(p*q)) * (2*(p:ℝ)*((5*(p:ℝ)-1)/8)) < 2*((p:ℝ)*q)-1 := by
    refine lt_of_le_of_lt (mul_le_mul_of_nonneg_right h c) ?_
    nlinarith only [p3, sq_nonneg ((p:ℝ)-3), mul_le_mul_of_nonneg_left ord (Nat.cast_nonneg p)]
  by_cases big : 11 ≤ p
  · exact sufficesSmall (afQBig hp hq big le)
  have oddP := hp.eq_two_or_odd
  have oddQ := hq.eq_two_or_odd
  by_cases low : p = 3
  · subst low
    rcases eq_or_lt_of_le le with rfl | lt
    · have h : Study03.massV (2*(3*3)) < 8/5 := afQ18
      push_cast
      linarith only [h]
    · have q5 : (5:ℝ) ≤ q := by exact_mod_cast (show 5 ≤ q by omega)
      have h := afMass hp hq pg le
      push_cast
      linarith only [h,q5]
  have p5 : 5 ≤ p := by omega
  rcases eq_or_lt_of_le le with rfl | lt
  · exact sufficesSmall (afQSquare hp p5)
  · have ne9 : p ≠ 9 := fun h => (by decide : ¬ Nat.Prime 9) (h ▸ hp)
    have p7 : (p:ℝ) ≤ 7 := by exact_mod_cast (show p ≤ 7 by omega)
    have gap : p+2 ≤ q := by omega
    have g : (p:ℝ)+2 ≤ q := by exact_mod_cast gap
    refine lt_of_le_of_lt (mul_le_mul_of_nonneg_right (afQDistinct hp hq p5 gap) c) ?_
    nlinarith only [p3, mul_le_mul_of_nonneg_left g (Nat.cast_nonneg p),
      mul_nonneg (sub_nonneg.mpr p7) (sub_nonneg.mpr p3)]

#print axioms afQMass
end Pairing.Work.Growth
