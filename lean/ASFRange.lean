import ASFCount
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Data.Finset.Prod
import Mathlib.Tactic.NormNum.Prime

noncomputable section
namespace Pairing.Work.Growth
open Finset
set_option maxHeartbeats 2100000

/-- The second-prime interval for fixed p in the half-exponent regime. -/
def asfQs (p : ℕ) := (Icc (max p 4096) (49999999 / p)).filter Nat.Prime

theorem asfQMem {p q : ℕ} (pg : 3 ≤ p) :
    q ∈ asfQs p ↔ q.Prime ∧ p ≤ q ∧ 4096 ≤ q ∧ 2*(p*q) < 10^8 := by
  rw [asfQs, mem_filter, mem_Icc, max_le_iff,
    Nat.le_div_iff_mul_le (by omega : 0 < p),mul_comm q p]
  constructor
  · rintro ⟨⟨⟨le,base⟩,upper⟩,hq⟩
    exact ⟨hq,le,base,by omega⟩
  · rintro ⟨hq,le,base,upper⟩
    exact ⟨⟨⟨le,base⟩,by omega⟩,hq⟩

theorem asfLarge {p q : ℕ} :
    p ∈ asfPrimes 7072 ∧ q ∈ asfQs p ↔
    p.Prime ∧ q.Prime ∧ 3 ≤ p ∧ p ≤ q ∧ 4096 ≤ q ∧
      114 < 2*(p*q) ∧ 2*(p*q) < 10^8 := by
  rw [asfMem]
  constructor
  · rintro ⟨⟨_,pg,hp⟩,h⟩
    obtain ⟨hq,le,base,upper⟩ := (asfQMem pg).mp h
    have := Nat.mul_le_mul pg base
    exact ⟨hp,hq,pg,le,base,by omega,upper⟩
  · rintro ⟨hp,hq,pg,le,base,_,upper⟩
    have bound : p < 7072 := by
      by_contra! big
      have := Nat.mul_le_mul big (big.trans le)
      omega
    exact ⟨⟨bound,pg,hp⟩,(asfQMem pg).mpr ⟨hq,le,base,upper⟩⟩

/-- Every one of the 907 families has an admissible graph, including
the equal-prime graph when p is at least 4099. -/
theorem asfWitness {p : ℕ} (mem : p ∈ asfPrimes 7072) : max p 4099 ∈ asfQs p := by
  obtain ⟨bound,pg,hp⟩ := asfMem.mp mem
  have qprime : (max p 4099).Prime := by
    rcases le_total p 4099 with h|h
    · rw [max_eq_right h]
      norm_num
    · rw [max_eq_left h]
      exact hp
  have small := Nat.mul_le_mul (show p ≤ 7071 by omega)
    (show max p 4099 ≤ 7071 by omega)
  exact (asfQMem pg).mpr ⟨qprime,le_max_left _ _,by omega,by omega⟩

theorem asfOccurs {p : ℕ} :
    (∃ q : ℕ, p.Prime ∧ q.Prime ∧ 3 ≤ p ∧ p ≤ q ∧ 4096 ≤ q ∧
      114 < 2*(p*q) ∧ 2*(p*q) < 10^8) ↔ p ∈ asfPrimes 7072 := by
  constructor
  · rintro ⟨q,h⟩
    exact (asfLarge.mpr h).1
  · intro h
    exact ⟨_,asfLarge.mp ⟨h,asfWitness h⟩⟩

theorem asfLargest : IsGreatest (↑(asfPrimes 7072) : Set ℕ) 7069 := by
  constructor
  · exact asfMem.mpr ⟨by decide,by decide,by norm_num⟩
  · intro p h
    obtain ⟨bound,_,hp⟩ := asfMem.mp h
    by_contra! big
    have : p = 7070 ∨ p = 7071 := by omega
    rcases this with rfl|rfl <;> norm_num at hp

def asfSmall := (asfPrimes 4096 ×ˢ asfPrimes 4096).filter
  (fun t => t.1 ≤ t.2 ∧ 114 < 2*(t.1*t.2))

theorem asfSmallMem {p q : ℕ} :
    (p,q) ∈ asfSmall ↔ p.Prime ∧ q.Prime ∧ 3 ≤ p ∧ p ≤ q ∧ q < 4096 ∧
      114 < 2*(p*q) ∧ 2*(p*q) < 10^8 := by
  simp only [asfSmall,mem_filter,mem_product,asfMem]
  constructor
  · rintro ⟨⟨⟨l,pg,hp⟩,⟨u,_,hq⟩⟩,le,lower⟩
    have := Nat.mul_le_mul l.le u.le
    exact ⟨hp,hq,pg,le,u,lower,by omega⟩
  · rintro ⟨hp,hq,pg,le,u,lower,_⟩
    exact ⟨⟨⟨le.trans_lt u,pg,hp⟩,⟨u,pg.trans le,hq⟩⟩,le,lower⟩

#print axioms asfLarge
#print axioms asfWitness
#print axioms asfOccurs
#print axioms asfLargest
#print axioms asfSmallMem
end Pairing.Work.Growth
