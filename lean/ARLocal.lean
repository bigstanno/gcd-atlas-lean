import ARPopulation

noncomputable section
namespace Pairing.Work.Growth
open Finset
set_option maxHeartbeats 1800000

private theorem arDiag (r : ℕ) (f : ℕ → ℝ) :
    ahQ (r+1) f = (∑ i ∈ range r, f i)^2 - ∑ i ∈ range r, f i^2 := by
  rw [ahQ,Nat.add_sub_cancel]
  exact (Study03.cross_eq r f).symm

private theorem arPowerSq (a : ℝ) (i : ℕ) :
    (ahPower 1 a i)^2 = ahPower 1 (2*a) i := by
  rw [ahPower, ahPower, ← Real.rpow_mul_natCast (by positivity)]
  push_cast
  rw [mul_comm a 2]

theorem arLocalX (r : ℕ) (a : ℝ) :
    anX r a = (arH r a)^2 - arH r (2*a) := by
  rw [anX, arDiag]
  simp only [arH, arPowerSq]

/-- Below both primes the only surviving gcd correction comes from even labels. -/
private theorem arParity {p q r : ℕ} (hp : p.Prime) (hq : q.Prime)
    (rp : r < p) (rq : r < q) (a : ℝ) {i : ℕ} (hi : i ∈ range r) :
    anLine (2*(p*q)) 1 a i = ahPower 1 (2*a) i +
      ((2:ℝ)^(2*a) - 1) * (ahPower 1 (2*a) i * abHit 2 i) := by
  have ir : i+1 ≤ r := mem_range.mp hi
  have np := Nat.not_dvd_of_pos_of_lt (Nat.succ_pos i) (ir.trans_lt rp)
  have nq := Nat.not_dvd_of_pos_of_lt (Nat.succ_pos i) (ir.trans_lt rq)
  have eq := Nat.Coprime.gcd_mul_right_cancel_right 2
    ((hp.coprime_iff_not_dvd.mpr np).mul_left (hq.coprime_iff_not_dvd.mpr nq))
  rw [anLine,one_mul,eq]
  by_cases h : 2 ∣ i+1
  · rw [Nat.gcd_eq_right h,abHit,ite_eq_left h]
    push_cast
    ring
  · have co := (Nat.prime_two.coprime_iff_not_dvd.mpr h).symm
    simp [abHit, h, co.gcd_eq_one]

theorem arLocalLine {p q r : ℕ} (hp : p.Prime) (hq : q.Prime)
    (rp : r < p) (rq : r < q) (a : ℝ) :
    (∑ i ∈ range r, anLine (2*(p*q)) 1 a i) =
      arH r (2*a) + (1-1/(2:ℝ)^(2*a))*arH (r/2) (2*a) := by
  rw [sum_congr rfl (fun _ hi => arParity hp hq rp rq a hi),
    sum_add_distrib, ← mul_sum, abHitSum]
  have scale (i : ℕ) : ahPower 1 (2*a) (2*(i+1)-1) =
      1/(2:ℝ)^(2*a) * ahPower 1 (2*a) i := by
    rw [anPower (by decide : 1 ≤ 2), Nat.cast_one, Nat.cast_ofNat,
      Real.div_rpow (by norm_num) (by norm_num), Real.one_rpow]
  simp only [scale, ← mul_sum, arH]
  have np : 0 < (2:ℝ)^(2*a) := by positivity
  field_simp

private theorem arLineSq (n : ℕ) (a : ℝ) (i : ℕ) :
    (anLine n 1 a i)^2 = anLine n 1 (2*a) i := by
  rw [anLine,anLine,mul_pow,arPowerSq,← Real.rpow_mul_natCast (by positivity)]
  push_cast
  rw [mul_comm (2*a) 2]

theorem arLocalZ {p q r : ℕ} (hp : p.Prime) (hq : q.Prime)
    (rp : r < p) (rq : r < q) (a : ℝ) :
    anZ (2*(p*q)) r 1 a =
      (arH r (2*a) + (1-1/(2:ℝ)^(2*a))*arH (r/2) (2*a))^2 -
      (arH r (4*a) + (1-1/(2:ℝ)^(4*a))*arH (r/2) (4*a)) := by
  rw [anZ,arDiag,arLocalLine hp hq rp rq]
  simp only [arLineSq,arLocalLine hp hq rp rq,show 2*(2*a)=4*a by ring]

/-- The odd step immediately above 2q has precisely p−1 multiples below 2pq. -/
theorem arGapPair {p q : ℕ} (pg : 3 ≤ p) (le : p ≤ q) :
    (2*(p*q)-1)/(2*q+1) = p-1 := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show p ≠ 0 by omega)
  rw [Nat.succ_sub_one]
  apply le_antisymm
  · apply Nat.le_of_lt_succ
    rw [Nat.div_lt_iff_lt_mul (by omega : 0 < 2*q+1)]
    exact lt_of_le_of_lt (Nat.sub_le _ _) (by nlinarith)
  · rw [Nat.le_div_iff_mul_le (by omega : 0 < 2*q+1)]
    exact Nat.le_sub_of_add_le (by nlinarith)

#print axioms arLocalX
#print axioms arLocalLine
#print axioms arLocalZ
#print axioms arGapPair
end Pairing.Work.Growth
