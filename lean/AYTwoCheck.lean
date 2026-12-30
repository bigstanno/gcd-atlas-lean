import AYTwo

namespace Pairing.Work.Growth.Dichotomy.Two.Audit
open Board
attribute [local irreducible] nScore
set_option maxRecDepth 8192

/-- Directly lock the public conclusion to the original ordered graph score
    and spell out both arithmetic cases independently of the helper predicates. -/
def promised : Prop := ∀ {n : ℕ} {a : ℝ}, 4 ≤ n →
    ((2 ∣ n ∧ 4 ∣ n ∧ ¬ 3 ∣ n) ∨
    (¬ 2 ∣ n ∧ ∀ r : ℕ, r.Prime → r ∣ n → ¬ (n.minFac < r ∧ r < 2*n.minFac))) →
    2 ≤ a → 1 < nScore a n

theorem locked : promised := @persistentTwo

-- An accepted mutation would make this build fail. These are contract
-- sensitivity checks. A rejected type does not disprove its proposition.
example : True := by
  fail_if_success
    have bad : ∀ {n : ℕ} {a : ℝ}, 4 ≤ n → 2 ≤ a → 1 < nScore a n := @persistentTwo
  fail_if_success
    have bad : ∀ {n : ℕ} {a : ℝ}, 4 ≤ n → IsPersistent n → 1 ≤ a → 1 < nScore a n := @persistentTwo
  fail_if_success
    have bad : ∀ {n : ℕ} {a : ℝ}, 4 ≤ n → IsPersistent n → 2 < a → 1 < nScore a n := @persistentTwo
  fail_if_success
    have bad : ∀ {n : ℕ} {a : ℝ}, 4 ≤ n → IsPersistent n → 2 ≤ a → 1 ≤ nScore a n := @persistentTwo
  fail_if_success
    have bad : ∀ {n : ℕ} {a : ℝ}, 4 ≤ n → IsPersistent n → 2 ≤ a → 1 < nScore a (n+1) := @persistentTwo
  fail_if_success
    have bad : ∀ {n : ℕ} {a : ℝ}, 4 ≤ n → IsPersistent n → 2 ≤ a → 1 < nScore (a+1) n := @persistentTwo
  trivial

#print axioms locked
end Pairing.Work.Growth.Dichotomy.Two.Audit
