import AEScore

namespace Pairing.Work.Growth.Dichotomy

/-- Parity-explicit classification of the high-exponent limit. -/
def IsPersistent (n : ℕ) : Prop :=
  (2 ∣ n ∧ 4 ∣ n ∧ ¬ 3 ∣ n) ∨
  (¬ 2 ∣ n ∧ ∀ r : ℕ, r.Prime → r ∣ n → ¬ (n.minFac < r ∧ r < 2*n.minFac))

/-- Reciprocal of the incident weight at exponent one on positive labels. -/
def cost (n i : ℕ) : ℕ := (i / Nat.gcd i n) * (n / Nat.gcd i n)

end Pairing.Work.Growth.Dichotomy
