import AMLow
import AMHMain
import ALXMain
noncomputable section
namespace Pairing.Work.Growth
open Finset Board
set_option maxHeartbeats 2300000
attribute [local irreducible] nScore ahDom
variable {p q n : ℕ} {a : ℝ}

/-- On the lower strip the same argument covers every block containing 1. -/
theorem amBoth (hn : 10^11 ≤ n) (card : n.divisors.card ≤ 8)
    (lo : 1/2048 ≤ a) (hi : a ≤ 3/8) :
    ahDom n a {1} ∧ ahDom n a {1,2} := by
  refine ⟨amLow hn card lo hi ?_ (by decide), amLow hn card lo hi ?_ (by decide)⟩
  · intro d hd
    rw [mem_singleton.mp hd]
    exact mem_Icc.mpr (by omega)
  · intro d hd
    simp only [mem_insert,mem_singleton] at hd
    exact mem_Icc.mpr (by omega)

theorem amLargeQ (le : p ≤ q) (size : 10^11 ≤ 2*(p*q)) : 4096 ≤ q := by
  by_contra! h
  have u := Nat.mul_le_mul (le.trans h.le) h.le
  omega

variable {K : Finset ℕ}

/-- Every block containing 1 and the larger prime beats all losses. -/
theorem amAnyBlock (ks : K ⊆ Icc 1 (2*(p*q)-1)) (one : 1 ∈ K) (inc : q ∈ K)
    (hp : p.Prime) (hq : q.Prime) (pg : 3 ≤ p) (le : p ≤ q)
    (size : 10^11 ≤ 2*(p*q)) (lo : 1/2048 ≤ a) (hi : a ≤ 1/2) :
    ahDom (2*(p*q)) a K := by
  rcases le_total a (3/8) with t|t
  · exact amLow size (ahCount hp hq) lo t ks one
  · exact amhHighBlock ks one inc hp hq pg le (by omega) t hi

theorem amDuo (hp : p.Prime) (hq : q.Prime) (pg : 3 ≤ p) (le : p ≤ q)
    (size : 10^11 ≤ 2*(p*q)) (lo : 1/2048 ≤ a) (hi : a ≤ 1/2) :
    ahDom (2*(p*q)) a {1,q} := by
  have ql := Nat.le_mul_of_pos_left q hp.pos
  refine amAnyBlock ?_ (by simp) (by simp) hp hq pg le size lo hi
  intro d hd
  simp only [mem_insert,mem_singleton] at hd
  exact mem_Icc.mpr (by omega)

/-- The net sum over all proper divisors of n beats even the full negative mass. -/
theorem amDominance (hp : p.Prime) (hq : q.Prime) (pg : 3 ≤ p) (le : p ≤ q)
    (size : 10^11 ≤ 2*(p*q)) (lo : 1/2048 ≤ a) (hi : a ≤ 1/2) :
    ahDom (2*(p*q)) a (ahInside (2*(p*q))) := by
  refine amAnyBlock (filter_subset _ _) ?_ ?_ hp hq pg le size lo hi
  · exact mem_filter.mpr ⟨mem_Icc.mpr (by omega),one_dvd _⟩
  · have := Nat.le_mul_of_pos_left q hp.pos
    exact mem_filter.mpr ⟨mem_Icc.mpr (by omega),⟨2*p,by ring⟩⟩

theorem amUnique (hp : p.Prime) (hq : q.Prime) (pg : 3 ≤ p) (le : p ≤ q)
    (size : 10^11 ≤ 2*(p*q)) :
    ∃! x : ℝ, 0 < x ∧ nScore x (2*(p*q)) = 1 := by
  apply ahSolve hp hq pg le
  intro a lo hi
  rw [aeCut,ite_eq_left (amLargeQ le size)] at hi
  exact amDominance hp hq pg le size lo.le hi.le

theorem amFiniteIff :
    (∀ p q : ℕ, p.Prime → q.Prime → 3 ≤ p → p ≤ q →
      ∃! a : ℝ, 0 < a ∧ nScore a (2*(p*q)) = 1) ↔
    (∀ p q : ℕ, p.Prime → q.Prime → 3 ≤ p → p ≤ q → 70 < 2*(p*q) →
      2*(p*q) < 10^11 → ∃! a : ℝ, 0 < a ∧ nScore a (2*(p*q)) = 1) := by
  constructor
  · exact fun h p q hp hq pg le _ _ => h p q hp hq pg le
  · intro h p q hp hq pg le
    rcases le_or_gt (2*(p*q)) 70 with tiny | mid
    · exact alUpTo70 hp hq pg le tiny
    rcases lt_or_ge (2*(p*q)) (10^11) with sm | big
    · exact h p q hp hq pg le mid sm
    · exact amUnique hp hq pg le big

#print axioms amDuo
#print axioms amUnique
#print axioms amFiniteIff
end Pairing.Work.Growth
