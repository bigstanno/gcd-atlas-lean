import Classification03
import Shuffle03
open Atlas Arrival Filter Set
open scoped Topology
noncomputable section
namespace Study03
set_option maxHeartbeats 2400000

def permutationMean (m : ℕ) := (∑ p, shuffleQ m p) / Fintype.card (Equiv.Perm (Fin m))
def twicePrime (n : ℕ) := ∃ p : ℕ, p.Prime ∧ 11 ≤ p ∧ n = 2*p

theorem permutationCriterion {n : ℕ} (hn : 4 ≤ n) :
    0 < permutationMean (n-1) ∧
    (shuffleQ (n-1) 1 < permutationMean (n-1) ↔ twicePrime n) ∧
    (permutationMean (n-1) < shuffleQ (n-1) 1 ↔ ¬twicePrime n) := by
  have h : 2 ≤ n-1 := by omega
  have p := expected_pos h
  unfold permutationMean twicePrime
  rw [averageQ h,identityQ]
  have s := (study03 hn).1
  rw [ratio,div_lt_one p] at s
  refine ⟨p,s,?_⟩
  rw [← s]
  have c := classification hn
  unfold verdict at c
  split at c
  · simp [c,not_lt.mpr c.le]
  · simp [c,not_lt.mpr c.le]

theorem tieThree : ratio 3 = 1 := by
  have p := expected_pos (by decide : 2 ≤ 2)
  change observed 2 / expected 2 = 1
  apply (div_eq_one_iff_eq p.ne').mpr
  rw [observed_eq,expected,edges_eq,cross_eq]
  norm_num [pairs,Finset.sum_range_succ,V]
  ring
#print axioms tieThree
#print axioms permutationCriterion
end Study03
