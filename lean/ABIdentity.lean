import ABBase

noncomputable section
namespace Pairing.Work.Growth
open Finset
set_option maxHeartbeats 1600000

private def abiEdge (i j : ℕ) : ℝ := Real.log (Arrival.kernel 1 i j)

private theorem abiLog (i j : ℕ) :
    abiEdge i j = 2 * abG i j - (abLog i + abLog j) := by
  have gcdp := Nat.gcd_pos_of_pos_left (j+1) (Nat.succ_pos i)
  have hi := Arrival.sizePos i
  have hj := Arrival.sizePos j
  rw [abiEdge, Study03.kernelValue, Real.log_div (by positivity) (mul_pos hi hj).ne',
    Real.log_pow, Real.log_mul hi.ne' hj.ne']
  simp only [abG, abLog, Arrival.size, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat]

private theorem abiZero (i : ℕ) : abiEdge i i = 0 := by
  rw [abiLog, abG, Nat.gcd_self, abLog]
  ring

private theorem abiSymm (i j : ℕ) : abiEdge i j = abiEdge j i := by
  rw [abiLog, abiLog, abG, abG, Nat.gcd_comm (i+1)]
  ring

private def abiRow (m i : ℕ) : ℝ := ∑ j ∈ range m, abiEdge i j

private theorem abiRowEq (m i : ℕ) :
    abiRow m i = -((m:ℝ)*abLog i - 2*abGRow m i) - abSum m := by
  unfold abiRow abGRow abSum
  simp only [abiLog, sum_sub_distrib, sum_add_distrib, ← mul_sum, sum_const,
    card_range, nsmul_eq_mul]
  ring

private theorem abiTotal (m : ℕ) :
    Study03.pairs m abiEdge = ∑ i ∈ range m, abiRow m i := by
  unfold Study03.pairs abiRow
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  split
  · subst j; exact (abiZero i).symm
  · rfl

private theorem abiMixed (m : ℕ) (x : ℕ → ℝ) :
    Study03.pairs m (fun i j => abiEdge i j * (x i + x j)) =
      2 * ∑ i ∈ range m, abiRow m i * x i := by
  have eq (i j : ℕ) :
      (if i=j then 0 else abiEdge i j * (x i + x j)) =
        abiEdge i j * x i + abiEdge j i * x j := by
    by_cases h : i = j
    · subst j; simp [abiZero]
    · rw [ite_eq_right h, mul_add, abiSymm i j]
  unfold Study03.pairs abiRow
  simp only [eq, sum_add_distrib, sum_mul, two_mul]
  rw [sum_comm (f := fun i j => abiEdge j i * x j)]

private theorem abiLeg (m : ℕ) (x : ℕ → ℝ) :
    Study03.pairs m (fun i j => x i + x j) =
      2 * ((m:ℝ) - 1) * ∑ i ∈ range m, x i := by
  have eq (i j : ℕ) :
      (if i=j then 0 else x i + x j) =
        (x i + x j) - (if i=j then 2*x i else 0) := by
    split
    · subst j; ring
    · ring
  have di (i : ℕ) (hi : i ∈ range m) :
      (∑ j ∈ range m, if i=j then 2*x i else 0) = 2*x i :=
    sum_ite_eq_of_mem _ i (fun _ => 2*x i) hi
  unfold Study03.pairs
  simp only [eq, sum_sub_distrib, sum_add_distrib]
  rw [sum_congr rfl di]
  simp only [sum_const, card_range, nsmul_eq_mul, ← mul_sum]
  ring

private theorem abiCross (m : ℕ) (f g : ℕ → ℝ) (a b : ℝ) :
    abCross m (fun i => -f i - a) (fun i => -g i - b) = abCross m f g := by
  have eq (i : ℕ) : (-f i - a) * (-g i - b) =
      f i * g i + f i * b + a * g i + a * b := by ring
  unfold abCross
  simp only [eq, sum_add_distrib, sum_sub_distrib, sum_neg_distrib, sum_const,
    card_range, nsmul_eq_mul, ← sum_mul, ← mul_sum]
  ring

/-- The log self-weight is zero, so the old edge admits full row sums.
The two endpoints give equal contributions to the centered product. -/
theorem abIdentity {m : ℕ} (hm : 2 ≤ m) :
    abC m * ((m:ℝ)^2 * ((m:ℝ)-1)) =
      2 * abCross m (fun i => (m:ℝ) * abLog i - 2 * abGRow m i)
        (fun i => abLog i - 2 * abIn m i) := by
  have mp : (2:ℝ) ≤ m := by exact_mod_cast hm
  have mp0 : (0:ℝ) < m := by linarith
  have mp1 : (0:ℝ) < m-1 := by linarith
  let x := fun i => abiEdge i m
  have mx : Study03.total (m:=m) (fun i j => abiEdge i j * (x i + x j)) =
      2 * ∑ i ∈ range m, abiRow m i * x i :=
    (Study03.bridge (fun i j => abiEdge i j * (x i + x j))).trans (abiMixed m x)
  have so : Study03.total (m:=m) (fun i j => abiEdge i j) =
      ∑ i ∈ range m, abiRow m i :=
    (Study03.bridge abiEdge).trans (abiTotal m)
  have sx : Study03.total (m:=m) (fun i j => x i + x j) =
      2 * ((m:ℝ) - 1) * ∑ i ∈ range m, x i :=
    (Study03.bridge (fun i j => x i + x j)).trans (abiLeg m x)
  calc
    _ = 2 * abCross m (abiRow m) x := by
      unfold abC aaCov abCross
      unfold x at mx sx
      unfold abiEdge at mx so sx
      rw [mx, so, sx]
      unfold x abiEdge
      field_simp
    _ = _ := by
      have ex : x = fun i => -(abLog i - 2 * abIn m i) - abLog m := by
        funext i
        dsimp only [x, abIn]
        rw [abiLog]
        ring
      rw [ex, show abiRow m = fun i =>
        -((m:ℝ)*abLog i - 2*abGRow m i) - abSum m from funext (abiRowEq m)]
      exact congrArg (2 * ·) (abiCross m _ _ _ _)

#print axioms abIdentity
end Pairing.Work.Growth
