import ABDiv
import Mathlib.Data.Nat.Factorization.PrimePow

noncomputable section
namespace Pairing.Work.Growth
open Finset ArithmeticFunction
set_option maxHeartbeats 1000000

/-- An arbitrary common truncation for two rows whose labels do not exceed b. -/
theorem acRowTo (m b i : ℕ) (hi : i < b) :
    abGRow m i =
      ∑ k ∈ range (b+1), vonMangoldt k * ((m / k : ℕ) : ℝ) * abHit k i := by
  calc
    _ = ∑ j ∈ range m, ∑ k ∈ range (b+1), vonMangoldt k * abHit k i * abHit k j := by
      refine sum_congr rfl fun j _ => ?_
      rw [show abG i j = abG j i by simp [abG, Nat.gcd_comm]]
      exact abGExpandTo b j i hi
    _ = _ := by
      rw [sum_comm]
      refine sum_congr rfl fun k _ => ?_
      rw [← mul_sum, abHits, mul_right_comm]

/-- After dividing x by p, only the largest p-power divisor of x drops
    out of its list of prime-power divisors. -/
theorem acPeelDvd {x p d k : ℕ} (hp : Nat.Prime p) (hd : d ∣ x) (hpd : p ∣ d)
    (hc : Nat.Coprime (x/d) p) (hpow : ∃ a : ℕ, d = p^a)
    (hk : IsPrimePow k) (hne : k ≠ d) : k ∣ x ↔ k ∣ x / p := by
  have hpx := dvd_trans hpd hd
  constructor
  · intro h
    obtain ⟨a, ha⟩ := hpow
    have hcd : Nat.Coprime (x/d) d := by
      have h' := hc.pow_right a
      rwa [← ha] at h'
    have hprod : k ∣ (x/d)*d := by rwa [Nat.div_mul_cancel hd]
    rw [Nat.dvd_div_iff_mul_dvd hpx]
    rcases (hcd.isPrimePow_dvd_mul hk).mp hprod with hh | hh
    · exact dvd_trans (Nat.mul_dvd_mul hpd (dvd_refl k)) ((Nat.dvd_div_iff_mul_dvd hd).mp hh)
    · rw [ha] at hh
      obtain ⟨t, ht, he⟩ := (Nat.dvd_prime_pow hp).mp hh
      have ht' : t < a := lt_of_le_of_ne ht (by intro hta; exact hne (he.trans (hta ▸ ha.symm)))
      apply dvd_trans _ hd
      rw [he, ha, ← pow_succ']
      exact pow_dvd_pow p ht'
  · exact fun h => dvd_trans h (Nat.div_dvd_of_dvd hpx)

theorem acPeel (m x p d : ℕ) (hx : 0 < x) (hp : Nat.Prime p) (hd : d ∣ x)
    (hpd : p ∣ d) (hc : Nat.Coprime (x/d) p) (hpow : ∃ a : ℕ, d = p^a) :
    abGRow m (x-1) = abGRow m (x/p-1) + ((m/d : ℕ):ℝ)*Real.log p := by
  have hpx := dvd_trans hpd hd
  have hpos : 0 < x / p := Nat.div_pos (Nat.le_of_dvd hx hpx) hp.pos
  have hle : x / p ≤ x := Nat.div_le_self x p
  have hnd : ¬ d ∣ x / p := by
    intro hd'
    have hh := (Nat.dvd_div_iff_mul_dvd hpx).mp hd'
    rw [Nat.mul_comm] at hh
    exact (hp.coprime_iff_not_dvd.mp hc.symm) ((Nat.dvd_div_iff_mul_dvd hd).mpr hh)
  have hlog : vonMangoldt d = Real.log p := by
    obtain ⟨a, ha⟩ := hpow
    have han : a ≠ 0 := by
      intro h
      apply hp.not_dvd_one
      simpa [ha, h] using hpd
    rw [ha, vonMangoldt_apply_pow han, vonMangoldt_apply_prime hp]
  rw [acRowTo m x (x-1) (by omega), acRowTo m x (x/p-1) (by omega),
    ← sub_eq_iff_eq_add', ← sum_sub_distrib, sum_eq_single d]
  · simp [abHit, Nat.sub_add_cancel hx, Nat.sub_add_cancel hpos, hd, hnd, hlog, mul_comm]
  · intro k _ hne
    by_cases hz : vonMangoldt k = 0
    · simp [hz]
    · have he := acPeelDvd hp hd hpd hc hpow (vonMangoldt_ne_zero_iff.mp hz) hne
      simp [abHit, Nat.sub_add_cancel hx, Nat.sub_add_cancel hpos, he]
  · intro h
    exact False.elim (h (mem_range.mpr (Nat.lt_succ_of_le (Nat.le_of_dvd hx hd))))

#print axioms acRowTo
#print axioms acPeelDvd
#print axioms acPeel

end Pairing.Work.Growth
