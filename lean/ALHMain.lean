import ALHBound
import ALHLow
import ALHConvex
import ALHEndpoint
noncomputable section
namespace Pairing.Work.Growth
open Finset Board
set_option maxHeartbeats 2300000
attribute [local irreducible] nScore ahDom
variable {p q n : ℕ} {a : ℝ}

/-- On the lower strip the same argument covers every block containing 1. -/
theorem alhLowBlocks (hn : 10^15 ≤ n) (card : n.divisors.card ≤ 8)
    (lo : 1/2048 ≤ a) (hi : a ≤ 3/8)
    {K : Finset ℕ} (sub : K ⊆ Icc 1 (n-1)) (one : 1 ∈ K) :
    ahDom n a K :=
  ahDomOfCondition (by omega) card (by linarith) (by linarith)
    (alhLow hn lo hi) sub one

theorem alhBoth (hn : 10^15 ≤ n) (card : n.divisors.card ≤ 8)
    (lo : 1/2048 ≤ a) (hi : a ≤ 3/8) :
    ahDom n a {1} ∧ ahDom n a {1,2} := by
  refine ⟨alhLowBlocks hn card lo hi ?_ (by decide), alhLowBlocks hn card lo hi ?_ (by decide)⟩
  · intro d hd
    rw [mem_singleton.mp hd]
    exact mem_Icc.mpr (by omega)
  · intro d hd
    simp only [mem_insert,mem_singleton] at hd
    exact mem_Icc.mpr (by omega)

theorem alhLargeQ (le : p ≤ q) (size : 10^15 ≤ 2*(p*q)) : 4096 ≤ q := by
  by_contra! h
  have u := Nat.mul_le_mul (le.trans h.le) h.le
  omega

variable {K : Finset ℕ}

theorem alhHighBlock (ks : K ⊆ Icc 1 (2*(p*q)-1)) (one : 1 ∈ K) (inc : q ∈ K)
    (hp : p.Prime) (hq : q.Prime) (pg : 3 ≤ p) (le : p ≤ q)
    (size : 10^15 ≤ 2*(p*q)) (lo : 3/8 ≤ a) (hi : a ≤ 1/2) :
    ahDom (2*(p*q)) a K := by
  have ha : 0 < a := by linarith
  have hn : 4 ≤ 2*(p*q) := by omega
  apply akTransfer ha ks
  have h := alhInterpolate hn (alhThreeEighths hp hq pg le size) (alhHalf hp hq pg size) lo hi
  unfold ajNull at h
  dsimp only at h
  rw [← mul_assoc] at h
  exact h.trans_le (alhStrong ks hq one inc pg le size lo hi)

/-- Every block containing 1 and the larger prime beats all losses. -/
theorem alhAnyBlock (ks : K ⊆ Icc 1 (2*(p*q)-1)) (one : 1 ∈ K) (inc : q ∈ K)
    (hp : p.Prime) (hq : q.Prime) (pg : 3 ≤ p) (le : p ≤ q)
    (size : 10^15 ≤ 2*(p*q)) (lo : 1/2048 ≤ a) (hi : a ≤ 1/2) :
    ahDom (2*(p*q)) a K := by
  rcases le_total a (3/8) with t|t
  · exact alhLowBlocks size (ahCount hp hq) lo t ks one
  · exact alhHighBlock ks one inc hp hq pg le (by omega) t hi

theorem alhDuo (hp : p.Prime) (hq : q.Prime) (pg : 3 ≤ p) (le : p ≤ q)
    (size : 10^15 ≤ 2*(p*q)) (lo : 1/2048 ≤ a) (hi : a ≤ 1/2) :
    ahDom (2*(p*q)) a {1,q} := by
  have ql := Nat.le_mul_of_pos_left q hp.pos
  refine alhAnyBlock ?_ (by simp) (by simp) hp hq pg le size lo hi
  intro d hd
  simp only [mem_insert,mem_singleton] at hd
  exact mem_Icc.mpr (by omega)

/-- The net sum over all proper divisors of n beats even the full negative mass. -/
theorem alhDominance (hp : p.Prime) (hq : q.Prime) (pg : 3 ≤ p) (le : p ≤ q)
    (size : 10^15 ≤ 2*(p*q)) (lo : 1/2048 ≤ a) (hi : a ≤ 1/2) :
    ahDom (2*(p*q)) a (ahInside (2*(p*q))) := by
  refine alhAnyBlock (filter_subset _ _) ?_ ?_ hp hq pg le size lo hi
  · exact mem_filter.mpr ⟨mem_Icc.mpr (by omega),one_dvd _⟩
  · have := Nat.le_mul_of_pos_left q hp.pos
    exact mem_filter.mpr ⟨mem_Icc.mpr (by omega),⟨2*p,by ring⟩⟩

theorem alhUnique (hp : p.Prime) (hq : q.Prime) (pg : 3 ≤ p) (le : p ≤ q)
    (size : 10^15 ≤ 2*(p*q)) :
    ∃! x : ℝ, 0 < x ∧ nScore x (2*(p*q)) = 1 := by
  apply ahSolve hp hq pg le
  intro a lo hi
  rw [aeCut,ite_eq_left (alhLargeQ le size)] at hi
  exact alhDominance hp hq pg le size lo.le hi.le

/-- A universal problem reduced to the family below one explicit bound. -/
theorem alhFiniteIff :
    (∀ p q : ℕ, p.Prime → q.Prime → 3 ≤ p → p ≤ q →
      ∃! x : ℝ, 0 < x ∧ nScore x (2*(p*q)) = 1) ↔
    (∀ p q : ℕ, p.Prime → q.Prime → 3 ≤ p → p ≤ q → 30 < 2*(p*q) →
      2*(p*q) < 10^15 → ∃! x : ℝ, 0 < x ∧ nScore x (2*(p*q)) = 1) := by
  constructor
  · exact fun h p q hp hq pg le _ _ => h p q hp hq pg le
  · intro h p q hp hq pg le
    rcases le_or_gt (2*(p*q)) 30 with tiny | mid
    · exact afUpTo30 hp hq pg le tiny
    rcases lt_or_ge (2*(p*q)) (10^15) with sm | big
    · exact h p q hp hq pg le mid sm
    · exact alhUnique hp hq pg le big

#print axioms alhBoth
#print axioms alhDominance
#print axioms alhUnique
#print axioms alhFiniteIff
end Pairing.Work.Growth
