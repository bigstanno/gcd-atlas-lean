import ZHinge

noncomputable section
namespace Pairing.Work.Growth
open Equiv Finset
set_option maxHeartbeats 3200000
set_option maxRecDepth 18000

variable {m n : ℕ}

/-- A fixed ordered pair of distinct indices has uniform images under a
    uniform permutation. This argument never enumerates permutations. -/
private theorem zCutRow (hm : 2 ≤ m) (f : Fin m → Fin m → ℝ)
    {i j : Fin m} (ne : i ≠ j) :
    (∑ σ : Perm (Fin m), Study03.off f (σ i) (σ j)) / Fintype.card (Perm (Fin m)) =
      Study03.total f / ((m:ℝ)*(m-1)) := by
  have re (σ : Perm (Fin m)) :
      Study03.shuffled (fun _ _ => 1) f σ = Study03.total f := by
    rw [← Study03.reindex f σ]
    refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
    by_cases h : a = b <;> simp [Study03.off,h]
  have row := Study03.factor (fun _ _ => 1) f ne
  simp only [Study03.constantTotal,re,sum_const,card_univ,nsmul_eq_mul] at row
  have h : (2:ℝ) ≤ m := by exact_mod_cast hm
  have h1 : 0 < (m:ℝ)-1 := by linarith
  rw [div_eq_div_iff (by positivity) (by positivity)]
  rw [mul_comm _ ((m:ℝ)*(m-1)),← row,mul_comm]

/-- Uniform shuffling of an arbitrary four-index function reduces to two
    independent ordered pairs, each constrained to have distinct entries. -/
theorem zPairTable (hm : 2 ≤ m) (f : Fin m → Fin m → Fin m → Fin m → ℝ) :
    (∑ σ : Perm (Fin m), Study03.total (fun i j => f i j (σ i) (σ j))) /
        Fintype.card (Perm (Fin m)) =
      Study03.total (fun i j => Study03.total (f i j)) / ((m:ℝ)*(m-1)) := by
  change (∑ σ : Perm (Fin m), ∑ i, ∑ j,
    Study03.off (fun a b => f a b (σ a) (σ b)) i j) / _ =
    (∑ i, ∑ j, Study03.off (fun a b => Study03.total (f a b)) i j) / _
  rw [sum_comm, sum_div, sum_div]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm, sum_div, sum_div]
  refine sum_congr rfl fun j _ => ?_
  by_cases h : i = j
  · simp [Study03.off,h]
  · have eq (σ : Perm (Fin m)) : σ i ≠ σ j := σ.injective.ne h
    simpa only [Study03.off,ite_eq_right h,ite_eq_right (eq _)] using zCutRow hm (f i j) h

/-- The old edge uses indices i,j and the incoming legs use k,l. -/
def zCutCell (t : ℝ) (i j k l : Fin m) : ℝ :=
  (max (Real.log (Arrival.kernel 1 i j *
    (Arrival.kernel 1 k m * Arrival.kernel 1 l m)) - t) 0)^2

/-- Exact permutation-free formula for the squared hinge gap. -/
theorem zCutTable (hn : 4 ≤ n) (t : ℝ) :
    let m := n-1
    let f := zCutCell (m:=m) t
    zGap n t = Study03.total (fun i j => f i j i j) -
      Study03.total (fun i j => Study03.total (f i j)) / ((m:ℝ)*(m-1)) := by
  dsimp only
  rw [← zPairTable (m:=n-1) (by omega) (zCutCell t)]
  rfl

/-- The upper-tail integral of a stop-loss difference uses half the
    difference of the two mean squared hinges. This fixes the normalization
    for a computation with ordered pairs. -/
theorem zCutNormalized (hn : 4 ≤ n) (t : ℝ) :
    let m := n-1
    let f := zCutCell (m:=m) t
    let D := (m:ℝ) * (m-1)
    zGap n t / (2*D) =
      Study03.total (fun i j => f i j i j) / (2*D) -
      Study03.total (fun i j => Study03.total (f i j)) / (2*D^2) := by
  dsimp only
  rw [zCutTable hn t,sub_div,div_div]
  congr 2
  ring


/-- One orientation of every unordered pair, following the numerical table. -/
def zCutLower (f : Fin m → Fin m → ℝ) : ℝ :=
  ∑ i, ∑ j, if j < i then f i j else 0

private theorem zCutTwice (f : Fin m → Fin m → ℝ) (symm : ∀ i j, f i j = f j i) :
    Study03.total f = 2 * zCutLower f := by
  unfold zCutLower Study03.total
  rw [two_mul]
  conv_rhs => rhs; rw [sum_comm]
  rw [← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [← sum_add_distrib]
  refine sum_congr rfl fun j _ => ?_
  unfold Study03.off
  rcases lt_trichotomy i j with h | h | h
  · simp [h.ne,h,h.not_gt,symm i j]
  · simp [h]
  · simp [h.ne',h,h.not_gt]

private theorem zCutSwap (t : ℝ) (i j k l : Fin m) :
    zCutCell t i j k l = zCutCell t j i k l := by
  have symm : Arrival.kernel 1 i j = Arrival.kernel 1 j i := by
    rw [Study03.kernelValue,Study03.kernelValue,Nat.gcd_comm,mul_comm (Arrival.size i)]
  unfold zCutCell
  rw [symm]

private theorem zCutLegSwap (t : ℝ) (i j k l : Fin m) :
    zCutCell t i j k l = zCutCell t i j l k := by
  unfold zCutCell
  rw [mul_comm (Arrival.kernel 1 k m) (Arrival.kernel 1 l m)]

/-- Exact normalization for the unordered-pair table. D counts ordered pairs,
    P counts unordered pairs, and the second sum uses independent pairs. -/
theorem zCutUnordered (hn : 4 ≤ n) (t : ℝ) :
    let m := n-1
    let f := zCutCell (m:=m) t
    let D := (m:ℝ) * (m-1)
    let P := D / 2
    zGap n t / (2*D) =
      zCutLower (fun i j => f i j i j) / (2*P) -
      zCutLower (fun i j => zCutLower (f i j)) / (2*P^2) := by
  let m := n-1
  let f := zCutCell (m:=m) t
  have diag := zCutTwice (fun i j => f i j i j) (fun i j =>
    (zCutSwap t i j i j).trans (zCutLegSwap t j i i j))
  have old (i j : Fin m) : Study03.total (f i j) = Study03.total (f j i) := by
    have h : f i j = f j i := by
      funext k l
      exact zCutSwap t i j k l
    rw [h]
  have both : Study03.total (fun i j => Study03.total (f i j)) =
      4 * zCutLower (fun i j => zCutLower (f i j)) := by
    rw [zCutTwice _ old]
    have leg (i j : Fin m) : Study03.total (f i j) = 2 * zCutLower (f i j) :=
      zCutTwice _ (zCutLegSwap t i j)
    simp only [zCutLower,leg,show (4:ℝ) = 2*2 by norm_num,mul_assoc,mul_sum,
      mul_ite,mul_zero]
  dsimp only
  rw [zCutNormalized hn t,diag,both]
  have scale (A B D : ℝ) :
      2*A / (2*D) - 4*B / (2*D^2) = A / (2*(D/2)) - B / (2*(D/2)^2) := by
    by_cases e : D = 0
    · simp [e]
    field_simp
    ring
  exact scale _ _ _

#print axioms zPairTable
#print axioms zCutTable
#print axioms zCutNormalized
#print axioms zCutUnordered
end Pairing.Work.Growth
