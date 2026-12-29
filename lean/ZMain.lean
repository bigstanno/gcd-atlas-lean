import ZAnchor
import ZCross
import ZShape
import ZRange
import ZEdgeHalf
import ZLegHalf
import ZTriSharp
noncomputable section
namespace Pairing.Work.Growth
open Board Finset Equiv Filter
open scoped Topology
set_option maxHeartbeats 3200000
set_option maxRecDepth 18000

variable {p q n : ℕ}
attribute [local irreducible] zObs zNull nScore

/-- The exponent-one estimate already used by Study 03 supplies the
initial strict inequality against the six permanent terms. -/
theorem zViaOriginal (hp : p.Prime) (hq : q.Prime) (pg : 3 ≤ p) (le : p ≤ q)
    (size : 145 ≤ 2*(p*q)) (g : Study03.Good (2*(p*q))) :
    ∃ v, ZShape (2*(p*q)) 1 v := by
  obtain ⟨ep,em⟩ := zLabel hp hq pg le
  have init := zGood size g
  rw [ep,em] at init
  exact zPairFrom hp hq pg le zero_le_one (init.trans_eq (by norm_num))

/-- A separate direct argument starts at one half and needs no finite
classification certificates or exceptional graph selection. -/
theorem zHalfPair (hp : p.Prime) (hq : q.Prime) (pg : 3 ≤ p) (le : p ≤ q) (big : 4096 ≤ q) :
    ∃ v, ZShape (2*(p*q)) (1/2) v := by
  have pq := Nat.le_mul_of_pos_left q hp.pos
  have hn : 4 ≤ 2*(p*q) := by omega
  exact zPairFrom hp hq pg le (by norm_num) (zHalfStart hn hp.pos (zEdgeHalf (by omega))
    (zLegHalf hp hq) (zHalfRange pg le big (by omega)))

/-- One fixed integer graph, and an unbounded exponent interval.
The root is above 3/2. Every exponent from 1/2 up to the root gives a
score above one, and every greater exponent gives a score below one. -/
theorem zGlobal (hp : p.Prime) (hq : q.Prime) (pg : 3 ≤ p) (le : p ≤ q)
    (size : 1000000 ≤ 2*(p*q)) (big : 4096 ≤ q) :
    nScore 1 (2*(p*q)) = Study03.ratio (2*(p*q)) ∧
    1 < Study03.ratio (2*(p*q)) ∧
    ∃ v : ℝ, 3/2 < v ∧ ZShape (2*(p*q)) (1/2) v ∧
      ∀ a : ℝ, 1/2 ≤ a → (nScore a (2*(p*q)) = 1 ↔ a = v) := by
  have s := zLargeStart hp hq size
  have h := nStudy03 (by omega : 4 ≤ 2*(p*q))
  obtain ⟨v,shape⟩ := zHalfPair hp hq pg le big
  exact ⟨h,s.1.trans_eq h,v,zBeyond shape (by norm_num) s.2,shape,zRootOnly shape⟩

theorem zPairMillion (hp : p.Prime) (hq : q.Prime) (pg : 3 ≤ p) (le : p ≤ q)
    (size : 1000000 ≤ 2*(p*q)) :
    ∃ v : ℝ, 3/2 < v ∧ ZShape (2*(p*q)) 1 v := by
  have bad : ¬Study03.rev (2*(p*q)) := by
    rintro ⟨_,_,pr⟩
    exact Nat.not_prime_mul hp.ne_one hq.ne_one (by simpa using pr)
  obtain ⟨v,h⟩ := zViaOriginal hp hq pg le (by omega) (Study03.tailGood size bad)
  exact ⟨v,zBeyond h (by norm_num) (zLargeStart hp hq size).2,h⟩

#print axioms zViaOriginal
#print axioms zHalfPair
#print axioms zGlobal
#print axioms zPairMillion
end Pairing.Work.Growth
