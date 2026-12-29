import ASFRange
import Mathlib.Tactic.IntervalCases
noncomputable section
namespace Pairing.Work.Growth
open Finset
set_option maxHeartbeats 2200000
set_option maxRecDepth 5000

/-- A composite up to 1581 has a divisor in [2,39], so a single gcd
with a factorial suffices. For p ≤ 39 stop the factorial just below p. -/
private def atgTest (p : ℕ) : Bool :=
  decide (3 ≤ p) && decide (Nat.gcd p (Nat.factorial (min 39 (p-1))) = 1)

private theorem atgTestIff {p : ℕ} (upper : p < 1582) :
    atgTest p = true ↔ 3 ≤ p ∧ p.Prime := by
  simp only [atgTest, Bool.and_eq_true, decide_eq_true_eq]
  refine and_congr_right fun pg => ?_
  change p.Coprime (min 39 (p-1)).factorial ↔ p.Prime
  constructor
  · intro h
    have hmin := (Nat.coprime_factorial_iff (by omega : p ≠ 1)).mp h
    by_contra nc
    have sq := Nat.minFac_sq_le_self (by omega : 0 < p) nc
    have ml : 40 ≤ p.minFac ∨ p ≤ p.minFac := by omega
    rcases ml with h1|h1
    · nlinarith
    · nlinarith
  · exact fun hp => hp.coprime_factorial_of_lt (by omega)

private theorem atgListCount (h : ℕ) (up : h ≤ 1582) :
    (asfPrimes h).card = ((List.range h).filter atgTest).length := by
  have eq : asfPrimes h = ((List.range h).filter atgTest).toFinset := by
    ext p
    rw [asfMem,List.mem_toFinset,List.mem_filter,List.mem_range]
    exact and_congr_right fun hp => (atgTestIff (hp.trans_le up)).symm
  rw [eq,List.toFinset_card_of_nodup (List.nodup_range.filter _)]

theorem atgCount : (asfPrimes 1582).card = 248 := by
  rw [atgListCount 1582 le_rfl]
  decide +kernel

/-- The second-prime interval for fixed p in the half-exponent regime. -/
def atgQs (p : ℕ) := (Icc (max p 1582) (2499999 / p)).filter Nat.Prime

theorem atgQMem {p q : ℕ} (pg : 3 ≤ p) :
    q ∈ atgQs p ↔ q.Prime ∧ p ≤ q ∧ 1582 ≤ q ∧ 2*(p*q) < 5000000 := by
  rw [atgQs, mem_filter, mem_Icc, max_le_iff,
    Nat.le_div_iff_mul_le (by omega : 0 < p),mul_comm q p]
  constructor
  · rintro ⟨⟨⟨le,base⟩,upper⟩,hq⟩
    exact ⟨hq,le,base,by omega⟩
  · rintro ⟨hq,le,base,upper⟩
    exact ⟨⟨⟨le,base⟩,by omega⟩,hq⟩

theorem atgLarge {p q : ℕ} :
    p ∈ asfPrimes 1582 ∧ q ∈ atgQs p ↔
    p.Prime ∧ q.Prime ∧ 3 ≤ p ∧ p ≤ q ∧ 1582 ≤ q ∧
      114 < 2*(p*q) ∧ 2*(p*q) < 5000000 := by
  rw [asfMem]
  constructor
  · rintro ⟨⟨_,pg,hp⟩,h⟩
    obtain ⟨hq,le,base,upper⟩ := (atgQMem pg).mp h
    have := Nat.mul_le_mul pg base
    exact ⟨hp,hq,pg,le,base,by omega,upper⟩
  · rintro ⟨hp,hq,pg,le,base,_,upper⟩
    have bound : p < 1582 := by
      by_contra! big
      have := Nat.mul_le_mul big (big.trans le)
      omega
    exact ⟨⟨bound,pg,hp⟩,(atgQMem pg).mpr ⟨hq,le,base,upper⟩⟩

theorem atgLargest : IsGreatest (↑(asfPrimes 1582) : Set ℕ) 1579 := by
  constructor
  · exact asfMem.mpr ⟨by decide,by decide,by norm_num⟩
  · intro p h
    obtain ⟨bound,_,hp⟩ := asfMem.mp h
    by_contra! big
    interval_cases p <;> norm_num at hp

/-- The largest smaller prime still fits the first available larger prime,
as 1579 * 1583 = 2499557. The same witness serves all 248 families. -/
theorem atgWitness {p : ℕ} (mem : p ∈ asfPrimes 1582) : 1583 ∈ atgQs p := by
  have bound : p ≤ 1579 := atgLargest.2 mem
  have small := Nat.mul_le_mul_right 1583 bound
  exact (atgQMem (asfMem.mp mem).2.1).mpr ⟨by norm_num,by omega,by omega,by omega⟩

/-- The simultaneous witness is the first possible q in each family. -/
theorem atgFirst {p : ℕ} (mem : p ∈ asfPrimes 1582) :
    IsLeast (↑(atgQs p) : Set ℕ) 1583 := by
  refine ⟨atgWitness mem,?_⟩
  intro q h
  obtain ⟨hq,_,l,_⟩ := (atgQMem (asfMem.mp mem).2.1).mp h
  by_contra! u
  interval_cases q
  norm_num at hq

theorem atgOccurs {p : ℕ} :
    (∃ q : ℕ, p.Prime ∧ q.Prime ∧ 3 ≤ p ∧ p ≤ q ∧ 1582 ≤ q ∧
      114 < 2*(p*q) ∧ 2*(p*q) < 5000000) ↔ p ∈ asfPrimes 1582 := by
  constructor
  · rintro ⟨q,h⟩
    exact (atgLarge.mpr h).1
  · intro h
    exact ⟨_,atgLarge.mp ⟨h,atgWitness h⟩⟩

def atgSmall := (asfPrimes 1582 ×ˢ asfPrimes 1582).filter
  (fun t => t.1 ≤ t.2 ∧ 114 < 2*(t.1*t.2))

theorem atgSmallMem {p q : ℕ} :
    (p,q) ∈ atgSmall ↔ p.Prime ∧ q.Prime ∧ 3 ≤ p ∧ p ≤ q ∧ q < 1582 ∧
      114 < 2*(p*q) ∧ 2*(p*q) < 5000000 := by
  simp only [atgSmall,mem_filter,mem_product,asfMem]
  constructor
  · rintro ⟨⟨⟨l,pg,hp⟩,⟨u,_,hq⟩⟩,le,lower⟩
    have := Nat.mul_le_mul (show p ≤ 1581 by omega) (show q ≤ 1581 by omega)
    exact ⟨hp,hq,pg,le,u,lower,by omega⟩
  · rintro ⟨hp,hq,pg,le,u,lower,_⟩
    exact ⟨⟨⟨le.trans_lt u,pg,hp⟩,⟨u,pg.trans le,hq⟩⟩,le,lower⟩

#print axioms atgCount
#print axioms atgQMem
#print axioms atgFirst
#print axioms atgLarge
#print axioms atgWitness
#print axioms atgOccurs
#print axioms atgLargest
#print axioms atgSmallMem
end Pairing.Work.Growth
