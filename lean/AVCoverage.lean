import AVRange
import AVCount
import AUCMain
noncomputable section
namespace Pairing.Work.Growth
open Finset Board Filter
open scoped Topology
set_option maxHeartbeats 3000000
variable {m n p q : ℕ} {a : ℝ}

attribute [local irreducible] nScore atgQs asfPrimes

/-- Count the set on which this proof works, and certify the conclusion
there. The complement is a remaining obligation, not a set of failures. -/
theorem avCoverage :
    let G := atgQs 3
    let T := G.filter (fun q => 150000 ≤ 6*q)
    let U := G.filter (fun q => 6*q < 150000)
    G.card = 66170 ∧ T.card = 63657 ∧ U.card = 2513 ∧
    962 * G.card < 1000 * T.card ∧
    (∀ q ∈ T, ∃! a : ℝ, 0 < a ∧ nScore a (2*(3*q)) = 1) ∧
    (atgFixed 3 ↔ ∀ q ∈ U, ∀ a : ℝ, 1/512 < a → a < 9/20 → 1 < nScore a (2*(3*q))) := by
  intro G T U
  refine ⟨avCountFull,avCountCovered,avCensusFixed,?_,?_,avxRemaining⟩
  · have fg : G.card = 66170 := avCountFull
    have ft : T.card = 63657 := avCountCovered
    rw [fg,ft]
    decide
  intro q h
  obtain ⟨e,b⟩ := mem_filter.mp h
  exact avUnique ((atgQMem le_rfl).mp e).1 (by omega)

/-- Exact residual for the entire doubled prime product conjecture. -/
theorem avGlobalIff :
    (∀ p q : ℕ, p.Prime → q.Prime → 3 ≤ p → p ≤ q →
      ∃! a : ℝ, 0 < a ∧ nScore a (2*(p*q)) = 1) ↔
    (aucLong 182 ∧ avRemaining ∧ ∀ p ∈ asfPrimes 1582, p ≠ 3 → atgFixed p) := by
  rw [aucFixedIff,← avxRemaining]
  have mem : 3 ∈ asfPrimes 1582 := by rw [asfMem]; exact ⟨by decide,le_rfl,Nat.prime_three⟩
  constructor
  · exact fun h => ⟨h.1,h.2 3 mem,fun p hp _ => h.2 p hp⟩
  rintro ⟨l,f,o⟩
  refine ⟨l,fun p hp => ?_⟩
  rcases eq_or_ne p 3 with rfl|ne
  · exact f
  · exact o p hp ne

#print axioms avCoverage
#print axioms avGlobalIff

end Pairing.Work.Growth
