import ANPMain
import AMMain
noncomputable section
namespace Pairing.Work.Growth
open Finset
set_option maxHeartbeats 2100000
variable {n d e r g : ℕ} {a : ℝ}
open Board
attribute [local irreducible] nScore

theorem anFiniteIff :
    (∀ p q : ℕ, p.Prime → q.Prime → 3 ≤ p → p ≤ q →
      ∃! a : ℝ, 0 < a ∧ nScore a (2*(p*q)) = 1) ↔
    (∀ p q : ℕ, p.Prime → q.Prime → 3 ≤ p → p ≤ q → 102 < 2*(p*q) →
      2*(p*q) < 10^11 → ∃! a : ℝ, 0 < a ∧ nScore a (2*(p*q)) = 1) := by
  constructor
  · exact fun h p q hp hq pg le _ _ => h p q hp hq pg le
  · intro h p q hp hq pg le
    rcases le_or_gt (2*(p*q)) 102 with tiny | mid
    · exact anpUpTo102 hp hq pg le tiny
    rcases lt_or_ge (2*(p*q)) (10^11) with sm | big
    · exact h p q hp hq pg le mid sm
    · exact amUnique hp hq pg le big
#print axioms anFiniteIff
end Pairing.Work.Growth
