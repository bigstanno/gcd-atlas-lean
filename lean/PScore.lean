import PLog
import NBridge
import Refine

noncomputable section
namespace Pairing.Work.Growth
open Board Finset Equiv
set_option maxHeartbeats 3000000
variable {m n : ℕ}

/-- Each factor of a shuffle term has log magnitude at most 2 log n. -/
theorem pLogEntry {i j : ℕ} (hi : i < n) (hj : j < n) :
    |Real.log (Arrival.kernel 1 i j)| ≤ 2 * Real.log n := by
  have bound (k : ℕ) (p : 0 < k) (u : k ≤ n) :
      0 ≤ Real.log k ∧ Real.log k ≤ Real.log n :=
    ⟨Real.log_nonneg (by exact_mod_cast p : (1:ℝ) ≤ k),
      Real.log_le_log (by exact_mod_cast p) (by exact_mod_cast u)⟩
  have gi := Nat.gcd_pos_of_pos_left (j+1) (Nat.succ_pos i)
  have u := bound (Nat.gcd (i+1) (j+1)) gi
    ((Nat.gcd_le_left _ (Nat.succ_pos i)).trans hi)
  have a := bound (i+1) (Nat.succ_pos _) hi
  have b := bound (j+1) (Nat.succ_pos _) hj
  rw [Study03.kernelValue,Arrival.size,Arrival.size,
    Real.log_div (by positivity) (by positivity),Real.log_mul (by positivity) (by positivity),
    Real.log_pow]
  push_cast at a b ⊢
  exact abs_le.mpr ⟨by linarith,by linarith⟩

/-- The old edge and the two incoming edges supply three log factors.
The permutation changes the incoming labels but preserves distinctness. -/
theorem pShuffleEnv (σ : Perm (Fin m)) :
    PEnvelope (6*Real.log ((m+1:ℕ):ℝ)) (fun x => nShuffle x m σ) := by
  unfold nShuffle Study03.shuffled
  apply pEnvSum
  intro i
  apply pEnvSum
  intro j
  by_cases h : i = j
  · simp only [Study03.off,h,ite_true,zero_mul]
    exact pEnvZero _
  simp only [Study03.off,ite_eq_right h,ite_eq_right (σ.injective.ne h)]
  let b := Real.log (Arrival.kernel 1 i j) +
    (Real.log (Arrival.kernel 1 (σ i) m) + Real.log (Arrival.kernel 1 (σ j) m))
  have bound : |b| ≤ 6*Real.log ((m+1:ℕ):ℝ) := by
    unfold b
    refine (abs_add_le _ _).trans ?_
    have a := pLogEntry (Nat.lt_succ_of_lt i.isLt) (Nat.lt_succ_of_lt j.isLt)
    have c := pLogEntry (Nat.lt_succ_of_lt (σ i).isLt) (Nat.lt_succ_self m)
    have d := pLogEntry (Nat.lt_succ_of_lt (σ j).isLt) (Nat.lt_succ_self m)
    exact (add_le_add a ((abs_add_le _ _).trans (add_le_add c d))).trans_eq (by ring)
  have eq (x : ℝ) :
      Arrival.kernel x i j * (Arrival.kernel x (σ i) m * Arrival.kernel x (σ j) m) =
        Real.exp (b*x) := by
    unfold b
    rw [add_mul,add_mul,Real.exp_add,Real.exp_add]
    simp only [Halves.power x,Real.rpow_def_of_pos (Study03.kn _ _)]
  simp_rw [eq]
  exact pEnvExp bound

theorem pShufflePos (hm : 2 ≤ m) (σ : Perm (Fin m)) (a : ℝ) :
    0 < nShuffle a m σ := by
  have pos (i j : ℕ) : 0 < Arrival.kernel a i j := by
    rw [Halves.power]
    exact Real.rpow_pos_of_pos (Study03.kn _ _) _
  let w := fun i j : Fin m =>
    Arrival.kernel a i j * (Arrival.kernel a (σ i) m * Arrival.kernel a (σ j) m)
  have eq : nShuffle a m σ = total w := by
    unfold nShuffle Study03.shuffled total
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    by_cases h : i = j
    · simp [h,off,Study03.off]
    simp only [Study03.off,off,w,ite_eq_right h,ite_eq_right (σ.injective.ne h)]
  rw [eq]
  exact posTotal hm (fun _ _ => mul_pos (pos _ _) (mul_pos (pos _ _) (pos _ _)))

/-- A uniform bound on the variation of the log slope for the exact
permutation score. There is no dependence on the number of permutations. -/
theorem pCurvature : ∃ B : ℝ, 0 < B ∧ ∀ n : ℕ, 4 ≤ n →
    (∀ x : ℝ, 0 < nScore x n) ∧ Differentiable ℝ (fun x => Real.log (nScore x n)) ∧
    ∀ x y : ℝ, |deriv (fun z => Real.log (nScore z n)) x -
      deriv (fun z => Real.log (nScore z n)) y| ≤ B * (Real.log n)^2 * |x-y| := by
  refine ⟨72,by norm_num,?_⟩
  intro n hn
  have hm : 2 ≤ n-1 := by omega
  have pm (x : ℝ) : 0 < ∑ σ, nShuffle x (n-1) σ :=
    sum_pos (fun σ _ => pShufflePos hm σ x) univ_nonempty
  have card : 0 < (Fintype.card (Perm (Fin (n-1))):ℝ) := by positivity
  have mean := pEnvSum (fun σ : Perm (Fin (n-1)) => pShuffleEnv σ)
  have g := pEnvRatio (pShuffleEnv 1) mean (pShufflePos hm 1) pm card
  refine ⟨fun x => div_pos (pShufflePos hm 1 x) (div_pos (pm x) card),g.1,?_⟩
  intro x y
  apply (g.2 x y).trans_eq
  rw [Nat.sub_add_cancel (by omega : 1 ≤ n)]
  ring

#print axioms pLogEntry
#print axioms pShuffleEnv
#print axioms pShufflePos
#print axioms pCurvature
end Pairing.Work.Growth
