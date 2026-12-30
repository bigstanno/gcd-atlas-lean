import AYScore
noncomputable section
namespace Direct4
open Seven Pairing.Work.Growth Finset Real
open Pairing.Board (nScore)
set_option maxHeartbeats 32000000
set_option maxRecDepth 50000
def rows : List Row := [
  (16,2,0),
  (24,0,1),
  (36,0,1),
  (48,0,2),
  (72,2,0),
  (96,0,1),
  (144,1,0)
]
theorem test : accepts rows = true := by decide +kernel
#print axioms test
private theorem decomp4 (a : ℝ) : atom a 4 = atom a 2 * (atom a 2) := by
  rw [show (4:ℕ) = 2*2 by decide, atomMul]
private theorem decomp6 (a : ℝ) : atom a 6 = atom a 2 * (atom a 3) := by
  rw [show (6:ℕ) = 2*3 by decide, atomMul]
private theorem decomp12 (a : ℝ) : atom a 12 = atom a 2 * (atom a 2 * (atom a 3)) := by
  rw [show (12:ℕ) = 2*6 by decide, atomMul,decomp6]
private theorem decomp8 (a : ℝ) : atom a 8 = atom a 2 * (atom a 2 * (atom a 2)) := by
  rw [show (8:ℕ) = 2*4 by decide, atomMul,decomp4]
private theorem decomp16 (a : ℝ) : atom a 16 = atom a 2 * (atom a 2 * (atom a 2 * (atom a 2))) := by
  rw [show (16:ℕ) = 2*8 by decide, atomMul,decomp8]
private theorem decomp24 (a : ℝ) : atom a 24 = atom a 2 * (atom a 2 * (atom a 2 * (atom a 3))) := by
  rw [show (24:ℕ) = 2*12 by decide, atomMul,decomp12]
private theorem decomp9 (a : ℝ) : atom a 9 = atom a 3 * (atom a 3) := by
  rw [show (9:ℕ) = 3*3 by decide, atomMul]
private theorem decomp18 (a : ℝ) : atom a 18 = atom a 2 * (atom a 3 * (atom a 3)) := by
  rw [show (18:ℕ) = 2*9 by decide, atomMul,decomp9]
private theorem decomp36 (a : ℝ) : atom a 36 = atom a 2 * (atom a 2 * (atom a 3 * (atom a 3))) := by
  rw [show (36:ℕ) = 2*18 by decide, atomMul,decomp18]
private theorem decomp48 (a : ℝ) : atom a 48 = atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 3)))) := by
  rw [show (48:ℕ) = 2*24 by decide, atomMul,decomp24]
private theorem decomp72 (a : ℝ) : atom a 72 = atom a 2 * (atom a 2 * (atom a 2 * (atom a 3 * (atom a 3)))) := by
  rw [show (72:ℕ) = 2*36 by decide, atomMul,decomp36]
private theorem decomp96 (a : ℝ) : atom a 96 = atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 3))))) := by
  rw [show (96:ℕ) = 2*48 by decide, atomMul,decomp48]
private theorem decomp144 (a : ℝ) : atom a 144 = atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 3 * (atom a 3))))) := by
  rw [show (144:ℕ) = 2*72 by decide, atomMul,decomp72]
theorem identity (a : ℝ) :
    6*obs 3 a - old 3 a*inc 3 a = 4*(total a rows + atom a 36 * (1-atom a 2)^3) := by
  simp only [obs,old,inc,Study03.total,Study03.off,Fin.sum_univ_succ]
  norm_num [kernel,aaDen]
  simp only [rows,total,decomp4, decomp6, decomp12, decomp16, decomp24, decomp36, decomp48, decomp72, decomp96, decomp144]
  push_cast
  ring
theorem score4 {a : ℝ} (ha : 0 < a) : 1 < nScore a 4 := by
  have ht := certified test ha
  have b : 0 < atom a 36 := by unfold atom; positivity
  have l : atom a 2 < 1 := rpow_lt_one (by norm_num) (by norm_num) ha
  have u := mul_pos b (pow_pos (sub_pos.mpr l) 3)
  rw [above (by decide : 4 ≤ 4) a]
  norm_num
  linarith only [identity a, ht, u]
#print axioms score4
end Direct4
