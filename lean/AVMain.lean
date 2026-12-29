import AVMiddle
import AVLMain
noncomputable section
namespace Pairing.Work.Growth
open Finset Board Filter
open scoped Topology
set_option maxHeartbeats 3000000
variable {m n p q : ℕ} {a : ℝ}
attribute [local irreducible] nScore

theorem avBelow (hq : q.Prime) (big : 25000 ≤ q) (ha : 0 < a) (hi : a ≤ 1/2) :
    1 < nScore a (2*(3*q)) := by
  rcases le_total 5000000 (6*q) with size|cap
  · exact atBelow Nat.prime_three hq le_rfl (by omega) (by omega) ha hi
  rcases le_total a (1/4) with small|lo
  · exact avlLow hq (by omega) (by omega) cap ha small
  rcases le_total a (2/5) with mid|up
  · exact avmMiddle hq big cap lo mid
  · exact avuUpper hq big up hi

theorem avShape (hq : q.Prime) (big : 25000 ≤ q) :
    let n := 2*(3*q)
    ∃ v : ℝ, 1/2 < v ∧ nScore v n = 1 ∧
      (∀ a : ℝ, 0 < a → a < v → 1 < nScore a n) ∧
      (∀ a : ℝ, v < a → nScore a n < 1) ∧
      StrictAntiOn (fun a => nScore a n) (Set.Ici v) := by
  intro n
  obtain ⟨v,h⟩ := atjHalfPair Nat.prime_three hq le_rfl (by omega) (by omega)
  have b := h.1
  refine ⟨v,b,h.2.1,?_,h.2.2.2⟩
  intro a ap lt
  rcases le_total a (1/2) with u|u
  · exact avBelow hq big ap u
  · exact h.2.2.1 a u lt

theorem avUnique (hq : q.Prime) (big : 25000 ≤ q) : ∃! a : ℝ, 0 < a ∧ nScore a (2*(3*q)) = 1 := by
  obtain ⟨v,lv,tie,before,after,_⟩ := avShape hq big
  refine ⟨v,⟨by linarith,tie⟩,?_⟩
  rintro a ⟨ap,eq⟩
  exact le_antisymm (le_of_not_gt fun gt => (after a gt).ne eq)
    (le_of_not_gt fun lt => (before a ap lt).ne' eq)


theorem avShortIff :
    (∀ q : ℕ, q.Prime → 1582 ≤ q → ∃! a : ℝ, 0 < a ∧ nScore a (2*(3*q)) = 1) ↔
    (∀ q : ℕ, q.Prime → 1582 ≤ q → q < 25000 → ∃! a : ℝ, 0 < a ∧ nScore a (2*(3*q)) = 1) := by
  refine ⟨fun f q hq l _ => f q hq l,fun f q hq l => ?_⟩
  rcases lt_or_ge q 25000 with t|t
  · exact f q hq l t
  · exact avUnique hq t

#print axioms avBelow
#print axioms avShape
#print axioms avUnique
#print axioms avShortIff

end Pairing.Work.Growth
