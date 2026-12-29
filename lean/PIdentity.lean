import PScore

noncomputable section
namespace Pairing.Work.Growth
open Board Finset
set_option maxHeartbeats 2200000

/-- Study03.total sums ordered pairs of distinct old vertices. Both
normalizations in the weighted clustering formula are strictly positive. -/
theorem pWeightsPos (a : ℝ) {n : ℕ} (hn : 4 ≤ n) :
    let m := n-1
    let w := fun i j : Fin m => Arrival.kernel a i j
    let v := fun i : Fin m => Arrival.kernel a i m
    0 < Study03.total (fun i j => v i * v j) ∧
    0 < Study03.total w / ((m:ℝ)*(m-1)) := by
  have hm : 2 ≤ n-1 := by omega
  have mm : (2:ℝ) ≤ ((n-1:ℕ):ℝ) := by exact_mod_cast hm
  have d : 0 < ((n-1:ℕ):ℝ) - 1 := by linarith
  have pos (i j : ℕ) : 0 < Arrival.kernel a i j := by
    rw [Halves.power]
    exact Real.rpow_pos_of_pos (Study03.kn _ _) _
  exact ⟨posTotal hm (fun _ _ => mul_pos (pos _ _) (pos _ _)),
    div_pos (posTotal hm (fun _ _ => pos _ _)) (mul_pos (by linarith) d)⟩

/-- The score equals weighted local clustering at vertex n divided by
the mean edge weight of the graph with vertex n removed. Vertex labels
in Arrival are shifted down by one. The proof uses the exact shuffle law. -/
theorem pIdentity (a : ℝ) {n : ℕ} (hn : 4 ≤ n) :
    let m := n-1
    let w := fun i j : Fin m => Arrival.kernel a i j
    let v := fun i : Fin m => Arrival.kernel a i m
    nScore a n =
      (Study03.total (fun i j => w i j * (v i * v j)) /
        Study03.total (fun i j => v i * v j)) /
      (Study03.total w / ((m:ℝ)*(m-1))) := by
  have hm : 2 ≤ n-1 := by omega
  have obs {m : ℕ} (w f : Fin m → Fin m → ℝ) :
      Study03.shuffled w f 1 = Study03.total (fun i j => w i j * f i j) := by
    unfold Study03.shuffled Study03.total
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    by_cases h : i = j <;> simp [Study03.off,h]
  dsimp only
  unfold nScore nShuffle
  rw [obs,Study03.uniform hm]
  simp only [div_eq_mul_inv,mul_inv_rev,inv_inv]
  ring

/-- Every graph ties its permutation mean at exponent zero.
The uniqueness result concerns a neighbourhood of the selected root. -/
theorem pZero {n : ℕ} (hn : 4 ≤ n) : nScore 0 n = 1 := by
  have flat (i j : ℕ) : Arrival.kernel 0 i j = 1 := by
    rw [Halves.power,Real.rpow_zero]
  have mm : (2:ℝ) ≤ ((n-1:ℕ):ℝ) := by exact_mod_cast (by omega : 2 ≤ n-1)
  have nz : ((n-1:ℕ):ℝ) * (((n-1:ℕ):ℝ)-1) ≠ 0 :=
    (mul_pos (by linarith) (by linarith)).ne'
  rw [pIdentity 0 hn]
  simp only [flat,one_mul,Study03.constantTotal,div_self nz,div_one]

#print axioms pWeightsPos
#print axioms pIdentity
#print axioms pZero
end Pairing.Work.Growth
