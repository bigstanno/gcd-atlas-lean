import ATGSplit
import AOQMain
noncomputable section
namespace Pairing.Work.Growth
open Board
attribute [local irreducible] nScore asfPrimes

theorem atgFiniteIff :
    (∀ p q : ℕ, p.Prime → q.Prime → 3 ≤ p → p ≤ q →
      ∃! a : ℝ, 0 < a ∧ nScore a (2*(p*q)) = 1) ↔
    (∀ p q : ℕ, p.Prime → q.Prime → 3 ≤ p → p ≤ q → 114 < 2*(p*q) →
      2*(p*q) < 5000000 → ∃! a : ℝ, 0 < a ∧ nScore a (2*(p*q)) = 1) :=
  atReduce 114 aoqUpTo114

theorem atgFixedIff :
    (∀ p q : ℕ, p.Prime → q.Prime → 3 ≤ p → p ≤ q →
      ∃! a : ℝ, 0 < a ∧ nScore a (2*(p*q)) = 1) ↔
    (atgLong ∧ ∀ p ∈ asfPrimes 1582, atgFixed p) :=
  atgFiniteIff.trans atgSplit

#print axioms atgFiniteIff
#print axioms atgFixedIff
end Pairing.Work.Growth
