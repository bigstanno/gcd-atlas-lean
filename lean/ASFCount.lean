import Mathlib.Data.Nat.Prime.Factorial
import Mathlib.Data.Finset.Range
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
noncomputable section
namespace Pairing.Work.Growth
open Finset
set_option maxHeartbeats 3600000
set_option maxRecDepth 16000

/-- Odd primes below the strict cutoff h. -/
def asfPrimes (h : ℕ) := (range h).filter fun p => 3 ≤ p ∧ p.Prime

theorem asfMem {h p : ℕ} :
    p ∈ asfPrimes h ↔ p < h ∧ 3 ≤ p ∧ p.Prime := by simp [asfPrimes]

/-- A composite up to 7071 has a divisor in [2,84], so a single gcd
with a factorial suffices. For p ≤ 84 stop the factorial just below p. -/
private def asfTest (p : ℕ) : Bool :=
  decide (3 ≤ p) && decide (Nat.gcd p (Nat.factorial (min 84 (p-1))) = 1)

private theorem asfTestIff {p : ℕ} (upper : p < 7072) :
    asfTest p = true ↔ 3 ≤ p ∧ p.Prime := by
  simp only [asfTest, Bool.and_eq_true, decide_eq_true_eq]
  refine and_congr_right fun pg => ?_
  change p.Coprime (min 84 (p-1)).factorial ↔ p.Prime
  constructor
  · intro h
    have hmin := (Nat.coprime_factorial_iff (by omega : p ≠ 1)).mp h
    by_contra nc
    have sq := Nat.minFac_sq_le_self (by omega : 0 < p) nc
    have ml : 85 ≤ p.minFac ∨ p ≤ p.minFac := by omega
    rcases ml with h1|h1
    · nlinarith
    · nlinarith
  · exact fun hp => hp.coprime_factorial_of_lt (by omega)

private theorem asfListCount (h : ℕ) (up : h ≤ 7072) :
    (asfPrimes h).card = ((List.range h).filter asfTest).length := by
  have eq : asfPrimes h = ((List.range h).filter asfTest).toFinset := by
    ext p
    rw [asfMem,List.mem_toFinset,List.mem_filter,List.mem_range]
    exact and_congr_right fun hp => (asfTestIff (hp.trans_le up)).symm
  rw [eq,List.toFinset_card_of_nodup (List.nodup_range.filter _)]

theorem asfCount : (asfPrimes 7072).card = 907 := by
  rw [asfListCount 7072 le_rfl]
  decide +kernel

theorem asfSmallCount : (asfPrimes 4096).card = 563 := by
  rw [asfListCount 4096 (by decide)]
  decide +kernel

#print axioms asfCount
#print axioms asfSmallCount
end Pairing.Work.Growth
