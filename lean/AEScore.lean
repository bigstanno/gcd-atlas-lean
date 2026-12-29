import AELogs
noncomputable section
namespace Pairing.Work.Growth
open Finset Board
set_option maxHeartbeats 2200000
variable {m n : ℕ} {a : ℝ}
def aeW (a : ℝ) (k : Fin m × Fin m) := Arrival.kernel a k.1 k.2
def aeV (a : ℝ) (k : Fin m × Fin m) :=
  Arrival.kernel a k.1 m * Arrival.kernel a k.2 m

theorem aeKernelExp (a : ℝ) (i j : ℕ) :
    Real.exp (a * Real.log (Arrival.kernel 1 i j)) = Arrival.kernel a i j := by
  rw [mul_comm, ← Real.rpow_def_of_pos (Study03.kn i j)]
  exact (Halves.power a i j).symm

theorem aeScoreIff (a : ℝ) (hn : 4 ≤ n) :
    1 < nScore a n ↔ 0 < aeCov (acPairs (n-1)) (aeW a) (aeV a) := by
  have hm : 2 ≤ n-1 := by omega
  have h := aePop hm
  obtain ⟨leg,edge⟩ := pWeightsPos a hn
  rw [pIdentity a hn, lt_div_iff₀ edge,one_mul, lt_div_iff₀ leg]
  simp only [aeCov,aeAs,aeW,aeV,sub_pos, ← mul_div_assoc]
  exact (div_lt_div_iff_of_pos_right h).symm

theorem aeShiftScore (a : ℝ) (hn : 4 ≤ n) :
    1 < nScore a n ↔ 0 < aeCov (acPairs (n-1))
      (fun i => Real.exp (a * aeX i)) (fun i => Real.exp (a * aeY i)) := by
  let m := n-1
  have x : (fun i : Fin m × Fin m => Real.exp (a * aeX i)) =
      (fun i => Real.exp (a*(2*abLog m)) * aeW a i) := by
    funext k
    rw [aeX,mul_add,Real.exp_add,aeKernelExp,mul_comm]; rfl
  have y : (fun i : Fin m × Fin m => Real.exp (a * aeY i)) =
      (fun i => Real.exp (a*(4*abLog m)) * aeV a i) := by
    funext k
    rw [aeY,mul_add,Real.exp_add,mul_add,Real.exp_add,aeKernelExp,aeKernelExp,mul_comm]; rfl
  rw [aeScoreIff a hn,x,y,aeCovScale]
  exact (mul_pos_iff_of_pos_left (by positivity)).symm
#print axioms aeScoreIff
#print axioms aeShiftScore
end Pairing.Work.Growth
