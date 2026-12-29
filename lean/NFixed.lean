import NBridge
import ContinuousGraph

noncomputable section
namespace Pairing.Board
open Pairing.Work
set_option maxHeartbeats 3200000
variable {p q n : ℕ} {a : ℝ}

/-- The unscaled shuffle on any fixed graph agrees with the continuous
gain function. The latter takes the incoming kernel in reversed order. -/
theorem nGain (hn : 1 ≤ n) (a : ℝ) : nScore a n = gain n a := by
  change score (fun i j : Fin (n-1) => Arrival.kernel a i j)
    (fun i j => Arrival.kernel a i (n-1) * Arrival.kernel a j (n-1)) = _
  have legEq (i : Fin (n-1)) : Arrival.kernel a i (n-1) = leg n a i := by
    rw [← nKernel,Nat.sub_add_cancel hn,leg,kernel,kernel,Nat.gcd_comm,mul_comm]
  simp only [legEq,← nKernel]
  rfl

theorem nScoreContinuous (hn : 3 ≤ n) : Continuous (fun x => nScore x n) := by
  simp_rw [nGain (by omega : 1 ≤ n)]
  exact gainC hn

/-- Both reference scores exceed one on the composite half of the large
even vertices. Only the analytic tails of the two classifications enter. -/
theorem nLarge (hn : 1000000 ≤ n) (h : ¬(n/2).Prime) :
    1 < nScore 1 n ∧ 1 < nScore (3/2) n := by
  have four : 4 ≤ n := by omega
  have m : 2 ≤ n-1 := by omega
  rw [nStudy03 four,nHalves four,Study03.ratio,Halves.ratio,
    one_lt_div (Study03.expected_pos m),one_lt_div (Halves.expected_pos m)]
  exact ⟨Study03.goodSign (by omega) (Study03.tailGood hn (fun r => h r.2.2)),
    Halves.goodSign (by omega) (Halves.tailGood hn (fun r => h r.2.2))⟩

/-- This is a root of one fixed graph as the exponent alone moves. -/
theorem nFixedRoot (hn : 1000000 ≤ n) (h : ¬(n/2).Prime)
    (ha : 3/2 < a) (low : nScore a n < 1) :
    ∃ x ∈ Set.Ioo (3/2) a, nScore x n = 1 := by
  exact intermediate_value_Ioo' ha.le (nScoreContinuous (by omega : 3 ≤ n)).continuousOn
    ⟨low,(nLarge hn h).2⟩

/-- In particular each low observation at a sufficiently large paired
vertex forces a root without interpolation between different primes. -/
theorem nFixed (hp : p.Prime) (hq : q.Prime) (hn : 1000000 ≤ 2*(p*q))
    (ha : 3/2 < a) (low : nScore a (2*(p*q)) < 1) :
    ∃ x ∈ Set.Ioo (3/2) a, nScore x (2*(p*q)) = 1 := by
  apply nFixedRoot hn _ ha low
  simpa using Nat.not_prime_mul hp.ne_one hq.ne_one

#print axioms nGain
#print axioms nScoreContinuous
#print axioms nLarge
#print axioms nFixedRoot
#print axioms nFixed
end Pairing.Board
