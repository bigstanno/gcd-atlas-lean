import AQCover
noncomputable section
namespace Pairing.Work.Growth
open Finset
set_option maxHeartbeats 2100000
variable {n d e r g : ℕ} {a : ℝ}

open Board
variable {p q : ℕ} {K : Finset ℕ}
attribute [local irreducible] nScore aoWins ahDom

theorem aqLower (hp : p.Prime) (hq : q.Prime) (pg : 3 ≤ p) (le : p ≤ q)
    (size : 10^8 ≤ 2*(p*q)) (lo : 1/2048 ≤ a) (hi : a ≤ 3/8)
    (ks : K ⊆ Icc 1 (2*(p*q)-1)) (one : 1 ∈ K) : aoWins (2*(p*q)) a K := by
  rcases le_total a (1/4) with h|h
  · exact aqEarlyWins size (ahCount hp hq) lo h ks one
  · exact aoMiddle hp hq pg le size h hi ks one

/-- For n ≥ 100 million a test on an open interval of length 1/8 suffices. -/
theorem aqRemaining (hp : p.Prime) (hq : q.Prime) (pg : 3 ≤ p) (le : p ≤ q)
    (size : 10^8 ≤ 2*(p*q)) :
    (∃! a : ℝ, 0 < a ∧ nScore a (2*(p*q)) = 1) ↔
      ∀ a : ℝ, 3/8 < a → a < 1/2 → 1 < nScore a (2*(p*q)) := by
  have big : 4096 ≤ q := by
    by_contra! h
    have := Nat.mul_le_mul (le.trans h.le) h.le
    omega
  rw [aeGapIff hp hq pg le,aeCut,ite_eq_left big]
  constructor
  · exact fun h a l u => h a (by linarith) u
  · intro h a l u
    rcases le_or_gt a (3/8) with hi | lg
    · have sub : ({1} : Finset ℕ) ⊆ Icc 1 (2*(p*q)-1) :=
        singleton_subset_iff.mpr (mem_Icc.mpr (by omega))
      exact ahToScore (by omega) (by linarith) sub
        (aoDominates (by omega) (by linarith)
          (aqLower hp hq pg le size l.le hi sub (mem_singleton_self _)))
    · exact h a lg u

#print axioms aqLower
#print axioms aqRemaining
end Pairing.Work.Growth
