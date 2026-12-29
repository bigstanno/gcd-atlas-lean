import APEarlyWins
import APBand
import APHighNull
import APTransfer
import ANFinal
noncomputable section
namespace Pairing.Work.Growth
open Finset
set_option maxHeartbeats 2100000
variable {n d e r g : ℕ} {a : ℝ}

open Board
attribute [local irreducible] nScore ahDom aoWins
variable {p q : ℕ} {K : Finset ℕ}

theorem apLargeQ (le : p ≤ q) (size : 10^9 ≤ 2*(p*q)) : 4096 ≤ q := by
  by_contra! h
  have u := Nat.mul_le_mul (le.trans h.le) h.le
  omega

/-- The upper bound on all losses obtained by grouping on the count
alone is strictly beaten by every block including 1 through exponent 2/5. -/
theorem apLower (ks : K ⊆ Icc 1 (2*(p*q)-1)) (one : 1 ∈ K)
    (hp : p.Prime) (hq : q.Prime) (pg : 3 ≤ p) (le : p ≤ q)
    (size : 10^9 ≤ 2*(p*q)) (lo : 1/2048 ≤ a) (hi : a ≤ 2/5) :
    aoWins (2*(p*q)) a K := by
  rcases le_total a (1/4) with t|u
  · exact apEarlyWins size (ahCount hp hq) lo t ks one
  rcases le_total a (3/8) with v|v
  · exact aoMiddle hp hq pg le (by omega) u v ks one
  · exact apUpperMiddle hp hq pg le size v hi ks one

/-- With q included we cover the whole remaining exponent interval. -/
theorem apCountOnly (ks : K ⊆ Icc 1 (2*(p*q)-1)) (one : 1 ∈ K) (inc : q ∈ K)
    (hp : p.Prime) (hq : q.Prime) (pg : 3 ≤ p) (le : p ≤ q)
    (size : 10^9 ≤ 2*(p*q)) (lo : 1/2048 ≤ a) (hi : a ≤ 1/2) :
    aoWins (2*(p*q)) a K := by
  rcases le_total a (2/5) with t|t
  · exact apLower ks one hp hq pg le size lo t
  · exact apTransfer ks hq one inc pg le size t hi (apHighNull hp hq pg le size t hi)

theorem apAnyBlock (ks : K ⊆ Icc 1 (2*(p*q)-1)) (one : 1 ∈ K) (inc : q ∈ K)
    (hp : p.Prime) (hq : q.Prime) (pg : 3 ≤ p) (le : p ≤ q)
    (size : 10^9 ≤ 2*(p*q)) (lo : 1/2048 ≤ a) (hi : a ≤ 1/2) :
    ahDom (2*(p*q)) a K :=
  aoDominates (by omega) (by linarith) (apCountOnly ks one inc hp hq pg le size lo hi)

theorem apDuo (hp : p.Prime) (hq : q.Prime) (pg : 3 ≤ p) (le : p ≤ q)
    (size : 10^9 ≤ 2*(p*q)) (lo : 1/2048 ≤ a) (hi : a ≤ 1/2) :
    ahDom (2*(p*q)) a {1,q} := by
  have ql := Nat.le_mul_of_pos_left q hp.pos
  refine apAnyBlock ?_ (by simp) (by simp) hp hq pg le size lo hi
  intro d hd
  simp only [mem_insert,mem_singleton] at hd
  exact mem_Icc.mpr (by omega)

/-- The net sum over all proper divisors of n beats even the full negative mass. -/
theorem apDominance (hp : p.Prime) (hq : q.Prime) (pg : 3 ≤ p) (le : p ≤ q)
    (size : 10^9 ≤ 2*(p*q)) (lo : 1/2048 ≤ a) (hi : a ≤ 1/2) :
    ahDom (2*(p*q)) a (ahInside (2*(p*q))) := by
  refine apAnyBlock (filter_subset _ _) ?_ ?_ hp hq pg le size lo hi
  · exact mem_filter.mpr ⟨mem_Icc.mpr (by omega),one_dvd _⟩
  · have := Nat.le_mul_of_pos_left q hp.pos
    exact mem_filter.mpr ⟨mem_Icc.mpr (by omega),⟨2*p,by ring⟩⟩

theorem apUnique (hp : p.Prime) (hq : q.Prime) (pg : 3 ≤ p) (le : p ≤ q)
    (size : 10^9 ≤ 2*(p*q)) :
    ∃! x : ℝ, 0 < x ∧ nScore x (2*(p*q)) = 1 := by
  apply ahSolve hp hq pg le
  intro a lo hi
  rw [aeCut,ite_eq_left (apLargeQ le size)] at hi
  exact apDominance hp hq pg le size lo.le hi.le

#print axioms apCountOnly
#print axioms apDominance
#print axioms apUnique
end Pairing.Work.Growth
