import PIdentity
import NFixed

noncomputable section
namespace Pairing.Work.Growth
open Board
set_option maxHeartbeats 3000000

/-- The original exponent-one statistic is simultaneously the normalized
permutation score and local weighted clustering divided by the mean old edge.
Both denominators in the clustering version are positive. -/
theorem zNormalized {n : ℕ} (hn : 4 ≤ n) :
    let m := n-1
    let w := fun i j : Fin m => Arrival.kernel 1 i j
    let v := fun i : Fin m => Arrival.kernel 1 i m
    let c := Study03.total (fun i j => v i * v j)
    let e := Study03.total w / ((m:ℝ)*(m-1))
    0 < c ∧ 0 < e ∧ 0 < Study03.permutationMean m ∧
    nScore 1 n = Study03.shuffleQ m 1 / Study03.permutationMean m ∧
    nScore 1 n = Study03.ratio n ∧
    Study03.ratio n = (Study03.total (fun i j => w i j * (v i * v j)) / c) / e := by
  have h := pWeightsPos 1 hn
  refine ⟨h.1,h.2,?_,rfl,nStudy03 hn,(nStudy03 hn).symm.trans (pIdentity 1 hn)⟩
  unfold Study03.permutationMean
  rw [Study03.averageQ (by omega)]
  exact Study03.expected_pos (by omega)

/-- Beyond the finite verification ranges the analytic estimates alone
give the complete sign classification at both reference exponents. -/
theorem zTail {n : ℕ} (hn : 1000000 ≤ n) :
    (nScore 1 n < 1 ↔ Study03.twicePrime n) ∧
    (1 < nScore 1 n ↔ ¬Study03.twicePrime n) ∧
    (nScore (3/2) n < 1 ↔ Study03.twicePrime n) ∧
    (1 < nScore (3/2) n ↔ ¬Study03.twicePrime n) := by
  have four : 4 ≤ n := by omega
  have m : 2 ≤ n-1 := by omega
  rw [nStudy03 four,nHalves four,Study03.ratio,Halves.ratio,
    div_lt_one (Study03.expected_pos m),one_lt_div (Study03.expected_pos m),
    div_lt_one (Halves.expected_pos m),one_lt_div (Halves.expected_pos m)]
  by_cases e : Study03.twicePrime n
  · obtain ⟨p,hp,_,rfl⟩ := e
    have a := Study03.twice hp (by omega)
    have b := Halves.twice hp (by omega)
    have rev : Study03.twicePrime (2*p) := ⟨p,hp,by omega,rfl⟩
    simp only [a,b,rev,not_lt.mpr a.le,not_lt.mpr b.le,not_true_eq_false,
      iff_self,and_self]
  · have bad : ¬Study03.rev n :=
      fun h => e ⟨n/2,h.2.2,by omega,(Nat.mul_div_cancel' h.2.1).symm⟩
    have bad' : ¬Halves.rev n :=
      fun h => e ⟨n/2,h.2.2,by omega,(Nat.mul_div_cancel' h.2.1).symm⟩
    have a := Study03.goodSign (by omega) (Study03.tailGood hn bad)
    have b := Halves.goodSign (by omega) (Halves.tailGood hn bad')
    simp only [a,b,e,not_lt.mpr a.le,not_lt.mpr b.le,not_false_eq_true,
      iff_self,and_self]

/-- No distinctness assumption on the two primes. -/
theorem zLargeStart {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hn : 1000000 ≤ 2*(p*q)) :
    1 < nScore 1 (2*(p*q)) ∧ 1 < nScore (3/2) (2*(p*q)) := by
  have h : ¬ Study03.twicePrime (2*(p*q)) := by
    rintro ⟨k,hk,_,e⟩
    exact Nat.not_prime_mul hp.ne_one hq.ne_one ((Nat.eq_of_mul_eq_mul_left (by decide) e).symm ▸ hk)
  exact ⟨(zTail hn).2.1.mpr h,(zTail hn).2.2.2.mpr h⟩

/-- A low score beyond 3/2 forces a crossing on this very graph, whose
exponent-one score is exactly the original normalized statistic. -/
theorem zLargeBridge {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hn : 1000000 ≤ 2*(p*q))
    {a : ℝ} (ha : 3/2 < a) (low : nScore a (2*(p*q)) < 1) :
    A p q 1 = Study03.ratio (2*(p*q)) ∧ 1 < Study03.ratio (2*(p*q)) ∧
    1 < A p q (3/2) ∧ ∃ x ∈ Set.Ioo (3/2) a, nScore x (2*(p*q)) = 1 := by
  obtain ⟨l,h⟩ := zLargeStart hp hq hn
  rw [nBridge hp.pos hq.pos,nBridge hp.pos hq.pos,← nStudy03 (by omega : 4 ≤ 2*(p*q))]
  exact ⟨rfl,l,h,nFixed hp hq hn ha low⟩

#print axioms zNormalized
#print axioms zTail
#print axioms zLargeStart
#print axioms zLargeBridge
end Pairing.Work.Growth
