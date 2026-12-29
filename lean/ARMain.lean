import ARHigh
import ARMiddle
noncomputable section
namespace Pairing.Work.Growth
open Finset
set_option maxHeartbeats 2100000
variable {n d e r g : ℕ} {a : ℝ}

open Board
attribute [local irreducible] nScore

/-- The exact score stays above one on the entire closed interval. -/
theorem arUniform {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (pg : 3 ≤ p) (le : p ≤ q)
    (size : 10^8 ≤ 2*(p*q)) (lo : 3/8 ≤ a) (hi : a ≤ 1/2) :
    1 < nScore a (2*(p*q)) := by
  rcases le_total a (2/5) with h|h
  · exact arMiddle hp hq pg le size lo h
  · exact arHigh hp hq pg le size h hi

theorem arUnique {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (pg : 3 ≤ p) (le : p ≤ q)
    (size : 10^8 ≤ 2*(p*q)) :
    ∃! a : ℝ, 0 < a ∧ nScore a (2*(p*q)) = 1 :=
  (aqRemaining hp hq pg le size).mpr fun _ lo hi =>
    arUniform hp hq pg le size lo.le hi.le

/-- Reuse any separately verified initial range, including the table through 114. -/
theorem arReduce (N : ℕ)
    (small : ∀ {p q : ℕ}, p.Prime → q.Prime → 3 ≤ p → p ≤ q → 2*(p*q) ≤ N →
      ∃! a : ℝ, 0 < a ∧ nScore a (2*(p*q)) = 1) :
    (∀ p q : ℕ, p.Prime → q.Prime → 3 ≤ p → p ≤ q →
      ∃! a : ℝ, 0 < a ∧ nScore a (2*(p*q)) = 1) ↔
    (∀ p q : ℕ, p.Prime → q.Prime → 3 ≤ p → p ≤ q → N < 2*(p*q) →
      2*(p*q) < 10^8 → ∃! a : ℝ, 0 < a ∧ nScore a (2*(p*q)) = 1) := by
  constructor
  · exact fun h p q hp hq pg le _ _ => h p q hp hq pg le
  · intro h p q hp hq pg le
    rcases le_or_gt (2*(p*q)) N with tiny | mid
    · exact small hp hq pg le tiny
    rcases lt_or_ge (2*(p*q)) (10^8) with sm | big
    · exact h p q hp hq pg le mid sm
    · exact arUnique hp hq pg le big


#print axioms arUniform
#print axioms arUnique
#print axioms arReduce
end Pairing.Work.Growth
