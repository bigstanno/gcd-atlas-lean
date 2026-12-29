import AHMargin
import AHExplicit
import AHTransfer
import AHHigh
import AHRefute
noncomputable section
namespace Pairing.Work.Growth
open Finset Board
set_option maxHeartbeats 2300000
attribute [local irreducible] nScore ahDom
variable {p q n : ℕ} {a : ℝ}

/-- On the lower strip the same argument covers every block containing 1. -/
theorem ahLow (hn : 10^40 ≤ n) (card : n.divisors.card ≤ 8)
    (lo : 1/2048 ≤ a) (hi : a ≤ 9/20)
    {K : Finset ℕ} (sub : K ⊆ Icc 1 (n-1)) (one : 1 ∈ K) :
    ahDom n a K :=
  ahDomOfCondition (by omega) card (by linarith) (by linarith)
    (ahExplicit hn lo hi) sub one

theorem ahBoth (hn : 10^40 ≤ n) (card : n.divisors.card ≤ 8)
    (lo : 1/2048 ≤ a) (hi : a ≤ 9/20) :
    ahDom n a {1} ∧ ahDom n a {1,2} := by
  refine ⟨ahLow hn card lo hi ?_ (by decide), ahLow hn card lo hi ?_ (by decide)⟩
  · intro d hd
    rw [mem_singleton.mp hd]
    exact mem_Icc.mpr (by omega)
  · intro d hd
    simp only [mem_insert,mem_singleton] at hd
    exact mem_Icc.mpr (by omega)

theorem ahLargeQ (le : p ≤ q) (size : 10^40 ≤ 2*(p*q)) : 4096 ≤ q := by
  by_contra! h
  have u := Nat.mul_le_mul (le.trans h.le) h.le
  omega

/-- The net sum over all proper divisors of n beats even the full negative mass. -/
theorem ahDominance (hp : p.Prime) (hq : q.Prime) (pg : 3 ≤ p) (le : p ≤ q)
    (size : 10^40 ≤ 2*(p*q)) (lo : 1/2048 ≤ a) (hi : a ≤ 1/2) :
    ahDom (2*(p*q)) a (ahInside (2*(p*q))) := by
  rcases le_total a (9/20) with t|t
  · exact ahLow size (ahCount hp hq) lo t (filter_subset _ _)
      (mem_filter.mpr ⟨mem_Icc.mpr (by omega),one_dvd _⟩)
  · exact ahTransfer (by omega) (by linarith)
      (ahHighExplicit hp hq pg le (by omega) t hi)

theorem ahUnique (hp : p.Prime) (hq : q.Prime) (pg : 3 ≤ p) (le : p ≤ q)
    (size : 10^40 ≤ 2*(p*q)) :
    ∃! x : ℝ, 0 < x ∧ nScore x (2*(p*q)) = 1 := by
  apply ahSolve hp hq pg le
  intro a lo hi
  rw [aeCut,ite_eq_left (ahLargeQ le size)] at hi
  exact ahDominance hp hq pg le size lo.le hi.le

/-- A universal problem reduced to the family below one explicit bound. -/
theorem ahFiniteIff :
    (∀ p q : ℕ, p.Prime → q.Prime → 3 ≤ p → p ≤ q →
      ∃! x : ℝ, 0 < x ∧ nScore x (2*(p*q)) = 1) ↔
    (∀ p q : ℕ, p.Prime → q.Prime → 3 ≤ p → p ≤ q → 30 < 2*(p*q) →
      2*(p*q) < 10^40 → ∃! x : ℝ, 0 < x ∧ nScore x (2*(p*q)) = 1) := by
  constructor
  · exact fun h p q hp hq pg le _ _ => h p q hp hq pg le
  · intro h p q hp hq pg le
    rcases le_or_gt (2*(p*q)) 30 with tiny | mid
    · exact afUpTo30 hp hq pg le tiny
    rcases lt_or_ge (2*(p*q)) (10^40) with sm | big
    · exact h p q hp hq pg le mid sm
    · exact ahUnique hp hq pg le big

#print axioms ahBoth
#print axioms ahDominance
#print axioms ahUnique
#print axioms ahFiniteIff
end Pairing.Work.Growth
