import ATUpper
import ATJHalf
import ATJMiddle
import ATLLower
noncomputable section
namespace Pairing.Work.Growth
open Board Finset
set_option maxHeartbeats 2500000
variable {p q : ℕ} {a : ℝ}
attribute [local irreducible] nScore

theorem atBigQ (le : p ≤ q) (size : 5000000 ≤ 2*(p*q)) : 1582 ≤ q := by
  by_contra! h
  have t : q ≤ 1581 := by omega
  have := Nat.mul_le_mul (le.trans t) t
  omega

/-- The lower estimate holds for all positive real exponents up to and including 1/2. -/
theorem atBelow (hp : p.Prime) (hq : q.Prime) (pg : 3 ≤ p) (le : p ≤ q)
    (size : 5000000 ≤ 2*(p*q)) (ha : 0 < a) (hi : a ≤ 1/2) :
    1 < nScore a (2*(p*q)) := by
  have big := atBigQ le size
  rcases le_total (3/8) a with h|h
  · exact atOfCore hp.pos hq.pos (by omega) (atWins hp hq pg le size h hi)
  rcases le_total (1/4) a with l|l
  · exact atjMiddle hp hq pg le size l h
  rcases le_total a (1/512) with t|t
  · exact asLarge hp hq pg le (by omega) ha t
  rcases le_total (10^7) (2*(p*q)) with up|up
  · exact asBelow hp hq pg le up ha hi
  exact atlLower hp hq pg le size up t l

theorem atShape (hp : p.Prime) (hq : q.Prime) (pg : 3 ≤ p) (le : p ≤ q)
    (size : 5000000 ≤ 2*(p*q)) :
    let n := 2*(p*q)
    ∃ v : ℝ, 3/2 < v ∧ nScore v n = 1 ∧
      (∀ a : ℝ, 0 < a → a < v → 1 < nScore a n) ∧
      (∀ a : ℝ, v < a → nScore a n < 1) ∧
      StrictAntiOn (fun a => nScore a n) (Set.Ici v) := by
  intro n
  obtain ⟨v,h⟩ := atjHalfPair hp hq pg le (atBigQ le size)
  have b := zBeyond h (by norm_num) (zLargeStart hp hq (by omega)).2
  refine ⟨v,b,h.2.1,?_,h.2.2.2⟩
  intro a ap lt
  rcases le_total a (1/2) with u|u
  · exact atBelow hp hq pg le size ap u
  · exact h.2.2.1 a u lt

theorem atUnique (hp : p.Prime) (hq : q.Prime) (pg : 3 ≤ p) (le : p ≤ q)
    (size : 5000000 ≤ 2*(p*q)) : ∃! a : ℝ, 0 < a ∧ nScore a (2*(p*q)) = 1 := by
  obtain ⟨v,lv,tie,before,after,_⟩ := atShape hp hq pg le size
  refine ⟨v,⟨by linarith,tie⟩,?_⟩
  rintro a ⟨ap,eq⟩
  exact le_antisymm (le_of_not_gt fun gt => (after a gt).ne eq)
    (le_of_not_gt fun lt => (before a ap lt).ne' eq)

/-- Reuse any separately verified initial range, including the table through 114. -/
theorem atReduce (N : ℕ)
    (small : ∀ {p q : ℕ}, p.Prime → q.Prime → 3 ≤ p → p ≤ q → 2*(p*q) ≤ N →
      ∃! a : ℝ, 0 < a ∧ nScore a (2*(p*q)) = 1) :
    (∀ p q : ℕ, p.Prime → q.Prime → 3 ≤ p → p ≤ q →
      ∃! a : ℝ, 0 < a ∧ nScore a (2*(p*q)) = 1) ↔
    (∀ p q : ℕ, p.Prime → q.Prime → 3 ≤ p → p ≤ q → N < 2*(p*q) →
      2*(p*q) < 5000000 → ∃! a : ℝ, 0 < a ∧ nScore a (2*(p*q)) = 1) := by
  constructor
  · exact fun h p q hp hq pg le _ _ => h p q hp hq pg le
  · intro h p q hp hq pg le
    rcases le_or_gt (2*(p*q)) N with tiny | mid
    · exact small hp hq pg le tiny
    rcases lt_or_ge (2*(p*q)) (5000000) with sm | big
    · exact h p q hp hq pg le mid sm
    · exact atUnique hp hq pg le big


#print axioms atBelow
#print axioms atShape
#print axioms atUnique
#print axioms atReduce
end Pairing.Work.Growth
