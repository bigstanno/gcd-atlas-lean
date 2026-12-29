import ASHalf
import ASQuarter
import ASJMiddle
import ASMMiddle
import ASFHigh
noncomputable section
namespace Pairing.Work.Growth
open Board Finset
set_option maxHeartbeats 2500000
variable {p q : ℕ} {a : ℝ}
attribute [local irreducible] nScore

theorem asBigQ (le : p ≤ q) (size : 10^7 ≤ 2*(p*q)) : 1664 ≤ q := by
  by_contra! h
  have := Nat.mul_le_mul (le.trans h.le) h.le
  omega

/-- The lower estimate holds for all positive real exponents up to and including 1/2. -/
theorem asBelow (hp : p.Prime) (hq : q.Prime) (pg : 3 ≤ p) (le : p ≤ q)
    (size : 10^7 ≤ 2*(p*q)) (ha : 0 < a) (hi : a ≤ 1/2) :
    1 < nScore a (2*(p*q)) := by
  have big := asBigQ le size
  rcases le_total (2/5) a with h|h
  · exact asfHigh hp hq pg le size h hi
  rcases le_total (3/8) a with hl|hl
  · exact asmMiddle hp hq pg le size hl h
  rcases le_total (1/4) a with l|l
  · exact asjMiddle hp hq pg le size l hl
  rcases le_total a (1/512) with u|u
  · exact asLarge hp hq pg le (by omega) ha u
  rcases le_total (10^8) (2*(p*q)) with large|up
  · have sub : ({1} : Finset ℕ) ⊆ Icc 1 (2*(p*q)-1) :=
      singleton_subset_iff.mpr (mem_Icc.mpr (by omega))
    exact ahToScore (by omega) ha sub (aoDominates (by omega) ha
      (aqLower hp hq pg le large (by linarith) hl sub (mem_singleton_self _)))
  rcases le_total a (1/128) with t|t
  · exact asTiny size (by omega) u t
  · exact asQuarter hp hq pg le size up t l

theorem asShape (hp : p.Prime) (hq : q.Prime) (pg : 3 ≤ p) (le : p ≤ q)
    (size : 10^7 ≤ 2*(p*q)) :
    let n := 2*(p*q)
    ∃ v : ℝ, 3/2 < v ∧ nScore v n = 1 ∧
      (∀ a : ℝ, 0 < a → a < v → 1 < nScore a n) ∧
      (∀ a : ℝ, v < a → nScore a n < 1) ∧
      StrictAntiOn (fun a => nScore a n) (Set.Ici v) := by
  intro n
  obtain ⟨v,h⟩ := asHalfPair hp hq pg le (asBigQ le size)
  have b := zBeyond h (by norm_num) (zLargeStart hp hq (by omega)).2
  refine ⟨v,b,h.2.1,?_,h.2.2.2⟩
  intro a ap lt
  rcases le_total a (1/2) with u|u
  · exact asBelow hp hq pg le size ap u
  · exact h.2.2.1 a u lt

theorem asUnique (hp : p.Prime) (hq : q.Prime) (pg : 3 ≤ p) (le : p ≤ q)
    (size : 10^7 ≤ 2*(p*q)) : ∃! a : ℝ, 0 < a ∧ nScore a (2*(p*q)) = 1 := by
  obtain ⟨v,lv,tie,before,after,_⟩ := asShape hp hq pg le size
  refine ⟨v,⟨by linarith,tie⟩,?_⟩
  rintro a ⟨ap,eq⟩
  exact le_antisymm (le_of_not_gt fun gt => (after a gt).ne eq)
    (le_of_not_gt fun lt => (before a ap lt).ne' eq)

/-- Reuse any separately verified initial range, including the table through 114. -/
theorem asReduce (N : ℕ)
    (small : ∀ {p q : ℕ}, p.Prime → q.Prime → 3 ≤ p → p ≤ q → 2*(p*q) ≤ N →
      ∃! a : ℝ, 0 < a ∧ nScore a (2*(p*q)) = 1) :
    (∀ p q : ℕ, p.Prime → q.Prime → 3 ≤ p → p ≤ q →
      ∃! a : ℝ, 0 < a ∧ nScore a (2*(p*q)) = 1) ↔
    (∀ p q : ℕ, p.Prime → q.Prime → 3 ≤ p → p ≤ q → N < 2*(p*q) →
      2*(p*q) < 10^7 → ∃! a : ℝ, 0 < a ∧ nScore a (2*(p*q)) = 1) := by
  constructor
  · exact fun h p q hp hq pg le _ _ => h p q hp hq pg le
  · intro h p q hp hq pg le
    rcases le_or_gt (2*(p*q)) N with tiny | mid
    · exact small hp hq pg le tiny
    rcases lt_or_ge (2*(p*q)) (10^7) with sm | big
    · exact h p q hp hq pg le mid sm
    · exact asUnique hp hq pg le big


#print axioms asBelow
#print axioms asShape
#print axioms asUnique
#print axioms asReduce
end Pairing.Work.Growth
