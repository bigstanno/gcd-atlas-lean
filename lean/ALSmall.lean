import ALHMain
import ALMain
noncomputable section
namespace Pairing.Work.Growth
open Board
set_option maxHeartbeats 2000000
attribute [local irreducible] nScore
variable {p q : ℕ}

theorem alSizes (hp : p.Prime) (hq : q.Prime) (pg : 3 ≤ p) (le : p ≤ q)
    (lo : 30 < 2*(p*q)) (hi : 2*(p*q) ≤ 70) :
    2*(p*q) = 42 ∨ 2*(p*q) = 50 ∨ 2*(p*q) = 66 ∨ 2*(p*q) = 70 := by
  have z : ∀ i j : Fin 12, i.val.Prime → j.val.Prime → 3 ≤ i.val → i.val ≤ j.val →
      30 < 2*(i.val*j.val) → 2*(i.val*j.val) ≤ 70 →
      (2*(i.val*j.val) = 42 ∨ 2*(i.val*j.val) = 50 ∨
        2*(i.val*j.val) = 66 ∨ 2*(i.val*j.val) = 70) := by decide +kernel
  have := Nat.mul_le_mul_right q pg
  exact z ⟨p,by omega⟩ ⟨q,by omega⟩ hp hq pg le lo hi

theorem alSmallOf (u : ∃! a : ℝ, 0 < a ∧ nScore a 42 = 1)
    (v : ∃! a : ℝ, 0 < a ∧ nScore a 66 = 1)
    (hp : p.Prime) (hq : q.Prime) (pg : 3 ≤ p) (le : p ≤ q) (hi : 2*(p*q) ≤ 70) :
    ∃! a : ℝ, 0 < a ∧ nScore a (2*(p*q)) = 1 := by
  rcases le_or_gt (2*(p*q)) 30 with t|t
  · exact afUpTo30 hp hq pg le t
  rcases alSizes hp hq pg le t hi with h | h | h | h
  · rw [h]; exact u
  · rw [h]; exact alUnique50
  · rw [h]; exact v
  · rw [h]; exact alUnique70

#print axioms alSizes
#print axioms alSmallOf
end Pairing.Work.Growth
