import AJCompare
import AJLow
import AJConvex
import AJEndpoint
import AIExample
noncomputable section
namespace Pairing.Work.Growth
open Finset Board
set_option maxHeartbeats 2300000
attribute [local irreducible] nScore ahDom
variable {p q n : ℕ} {a : ℝ}

/-- On the lower strip the same argument covers every block containing 1. -/
theorem ajLowBlocks (hn : 10^19 ≤ n) (card : n.divisors.card ≤ 8)
    (lo : 1/2048 ≤ a) (hi : a ≤ 2/5)
    {K : Finset ℕ} (sub : K ⊆ Icc 1 (n-1)) (one : 1 ∈ K) :
    ahDom n a K :=
  ahDomOfCondition (by omega) card (by linarith) (by linarith)
    (ajLow hn lo hi) sub one

theorem ajBoth (hn : 10^19 ≤ n) (card : n.divisors.card ≤ 8)
    (lo : 1/2048 ≤ a) (hi : a ≤ 2/5) :
    ahDom n a {1} ∧ ahDom n a {1,2} := by
  refine ⟨ajLowBlocks hn card lo hi ?_ (by decide), ajLowBlocks hn card lo hi ?_ (by decide)⟩
  · intro d hd
    rw [mem_singleton.mp hd]
    exact mem_Icc.mpr (by omega)
  · intro d hd
    simp only [mem_insert,mem_singleton] at hd
    exact mem_Icc.mpr (by omega)

theorem ajLargeQ (le : p ≤ q) (size : 10^19 ≤ 2*(p*q)) : 4096 ≤ q := by
  by_contra! h
  have u := Nat.mul_le_mul (le.trans h.le) h.le
  omega

theorem ajHighBlock (hp : p.Prime) (hq : q.Prime) (pg : 3 ≤ p) (le : p ≤ q)
    (size : 10^19 ≤ 2*(p*q)) (lo : 2/5 ≤ a) (hi : a ≤ 1/2) :
    ahDom (2*(p*q)) a (ahInside (2*(p*q))) := by
  have ha : 0 < a := by linarith
  have hn : 4 ≤ 2*(p*q) := by omega
  apply ahTransfer hn ha
  have h := ajInterpolate hn (ajTwoFifths hp hq pg le size) (ajHalf hp hq pg size) lo hi
  have e : (↑(2*(p*q)-1:ℕ):ℝ) = (↑(2*(p*q):ℕ):ℝ)-1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ 2*(p*q)),Nat.cast_one]
  rw [← e] at h
  unfold ajNull at h
  dsimp only at h
  rw [← mul_assoc] at h
  exact h.trans_le ((ajCompare pg le lo hi).trans (aiClique pg le ha))

/-- The net sum over all proper divisors of n beats even the full negative mass. -/
theorem ajDominance (hp : p.Prime) (hq : q.Prime) (pg : 3 ≤ p) (le : p ≤ q)
    (size : 10^19 ≤ 2*(p*q)) (lo : 1/2048 ≤ a) (hi : a ≤ 1/2) :
    ahDom (2*(p*q)) a (ahInside (2*(p*q))) := by
  rcases le_total a (2/5) with t|t
  · exact ajLowBlocks size (ahCount hp hq) lo t (filter_subset _ _)
      (mem_filter.mpr ⟨mem_Icc.mpr (by omega),one_dvd _⟩)
  · exact ajHighBlock hp hq pg le (by omega) t hi

theorem ajUnique (hp : p.Prime) (hq : q.Prime) (pg : 3 ≤ p) (le : p ≤ q)
    (size : 10^19 ≤ 2*(p*q)) :
    ∃! x : ℝ, 0 < x ∧ nScore x (2*(p*q)) = 1 := by
  apply ahSolve hp hq pg le
  intro a lo hi
  rw [aeCut,ite_eq_left (ajLargeQ le size)] at hi
  exact ajDominance hp hq pg le size lo.le hi.le

/-- A universal problem reduced to the family below one explicit bound. -/
theorem ajFiniteIff :
    (∀ p q : ℕ, p.Prime → q.Prime → 3 ≤ p → p ≤ q →
      ∃! x : ℝ, 0 < x ∧ nScore x (2*(p*q)) = 1) ↔
    (∀ p q : ℕ, p.Prime → q.Prime → 3 ≤ p → p ≤ q → 30 < 2*(p*q) →
      2*(p*q) < 10^19 → ∃! x : ℝ, 0 < x ∧ nScore x (2*(p*q)) = 1) := by
  constructor
  · exact fun h p q hp hq pg le _ _ => h p q hp hq pg le
  · intro h p q hp hq pg le
    rcases le_or_gt (2*(p*q)) 30 with tiny | mid
    · exact afUpTo30 hp hq pg le tiny
    rcases lt_or_ge (2*(p*q)) (10^19) with sm | big
    · exact h p q hp hq pg le mid sm
    · exact ajUnique hp hq pg le big

#print axioms ajBoth
#print axioms ajDominance
#print axioms ajUnique
#print axioms ajFiniteIff
end Pairing.Work.Growth
