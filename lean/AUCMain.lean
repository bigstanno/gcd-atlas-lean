import AUCGrid130
import AUCGrid138
import AUCGrid154
import AUCGrid170
import AUCGrid174
import AUCGrid182
import AUCFront
noncomputable section
namespace Pairing.Work.Growth
open Board
attribute [local irreducible] nScore aucOpen asfPrimes
set_option maxHeartbeats 5200000
set_option maxRecDepth 8000

theorem aucNext {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (pg : 3 ≤ p)
    (le : p ≤ q) (lo : 114 < 2*(p*q)) (up : 2*(p*q) ≤ 182) :
    2*(p*q) = 130 ∨ 2*(p*q) = 138 ∨ 2*(p*q) = 154 ∨ 2*(p*q) = 170 ∨ 2*(p*q) = 174 ∨ 2*(p*q) = 182 := by
  have check : ∀ i j : Fin 31, i.val.Prime → j.val.Prime → 3 ≤ i.val → i.val ≤ j.val →
      114 < 2*(i.val*j.val) → 2*(i.val*j.val) ≤ 182 →
        2*(i.val*j.val) = 130 ∨ 2*(i.val*j.val) = 138 ∨ 2*(i.val*j.val) = 154 ∨ 2*(i.val*j.val) = 170 ∨ 2*(i.val*j.val) = 174 ∨ 2*(i.val*j.val) = 182 := by
    decide +kernel
  have := Nat.mul_le_mul_right q pg
  exact check ⟨p,by omega⟩ ⟨q,by omega⟩ hp hq pg le lo up

theorem aucUpTo {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (pg : 3 ≤ p)
    (le : p ≤ q) (small : 2*(p*q) ≤ 182) :
    ∃! a : ℝ, 0 < a ∧ nScore a (2*(p*q)) = 1 := by
  rcases le_or_gt (2*(p*q)) 114 with tiny | g
  · exact aoqUpTo114 hp hq pg le tiny
  rcases aucNext hp hq pg le g small with h | h | h | h | h | h
  · rw [h]
    exact aucUnique130
  · rw [h]
    exact aucUnique138
  · rw [h]
    exact aucUnique154
  · rw [h]
    exact aucUnique170
  · rw [h]
    exact aucUnique174
  · rw [h]
    exact aucUnique182

theorem aucPending : (aucOpen 182).card = 30859 := by
  have cut : (aucRemoved 182 31).card = 6 := by decide +kernel
  have h := aucCard (N:=182) (B:=31) (by decide) (by decide)
  rw [cut] at h
  omega

theorem aucFirst :
    IsLeast {n : ℕ | 182 < n ∧ n < 5000000 ∧
      ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3 ≤ p ∧ p ≤ q ∧ n = 2*(p*q)} 186 := by
  constructor
  · exact ⟨by decide,by decide,3,31,by decide,by decide,by decide,by decide,rfl⟩
  · rintro n ⟨lo,_,p,q,hp,hq,pg,le,rfl⟩
    by_contra! small
    have test : ∀ i j : Fin 32, i.val.Prime → j.val.Prime → 3 ≤ i.val → i.val ≤ j.val →
        182 < 2*(i.val*j.val) → 186 ≤ 2*(i.val*j.val) := by decide +kernel
    have := Nat.mul_le_mul_right q pg
    exact small.not_ge (test ⟨p,by omega⟩ ⟨q,by omega⟩ hp hq pg le lo)

theorem aucFiniteIff :
    (∀ p q : ℕ, p.Prime → q.Prime → 3 ≤ p → p ≤ q →
      ∃! a : ℝ, 0 < a ∧ nScore a (2*(p*q)) = 1) ↔
    (∀ p q : ℕ, p.Prime → q.Prime → 3 ≤ p → p ≤ q → 182 < 2*(p*q) →
      2*(p*q) < 5000000 → ∃! a : ℝ, 0 < a ∧ nScore a (2*(p*q)) = 1) :=
  atReduce 182 aucUpTo

theorem aucFixedIff :
    (∀ p q : ℕ, p.Prime → q.Prime → 3 ≤ p → p ≤ q →
      ∃! a : ℝ, 0 < a ∧ nScore a (2*(p*q)) = 1) ↔
    (aucLong 182 ∧ ∀ p ∈ asfPrimes 1582, atgFixed p) :=
  aucSplit 182 aucUpTo

#print axioms aucNext
#print axioms aucUpTo
#print axioms aucPending
#print axioms aucFirst
#print axioms aucFiniteIff
#print axioms aucFixedIff
end Pairing.Work.Growth
