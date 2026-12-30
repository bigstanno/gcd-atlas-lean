import AYScore
noncomputable section
namespace Direct5
open Seven Pairing.Work.Growth Finset Real
open Pairing.Board (nScore)
set_option maxHeartbeats 32000000
set_option maxRecDepth 50000
def rows : List Row := [
  (100,4,0),
  (150,0,3),
  (200,0,3),
  (225,5,0),
  (300,0,5),
  (400,9,0),
  (450,0,2),
  (600,0,6),
  (800,0,1),
  (900,3,0),
  (1200,0,3),
  (1800,0,2),
  (2400,0,1),
  (3600,5,0)
]
theorem test : accepts rows = true := by decide +kernel
#print axioms test
private theorem decomp4 (a : ℝ) : atom a 4 = atom a 2 * (atom a 2) := by
  rw [show (4:ℕ) = 2*2 by decide, atomMul]
private theorem decomp6 (a : ℝ) : atom a 6 = atom a 2 * (atom a 3) := by
  rw [show (6:ℕ) = 2*3 by decide, atomMul]
private theorem decomp10 (a : ℝ) : atom a 10 = atom a 2 * (atom a 5) := by
  rw [show (10:ℕ) = 2*5 by decide, atomMul]
private theorem decomp12 (a : ℝ) : atom a 12 = atom a 2 * (atom a 2 * (atom a 3)) := by
  rw [show (12:ℕ) = 2*6 by decide, atomMul,decomp6]
private theorem decomp15 (a : ℝ) : atom a 15 = atom a 3 * (atom a 5) := by
  rw [show (15:ℕ) = 3*5 by decide, atomMul]
private theorem decomp20 (a : ℝ) : atom a 20 = atom a 2 * (atom a 2 * (atom a 5)) := by
  rw [show (20:ℕ) = 2*10 by decide, atomMul,decomp10]
private theorem decomp25 (a : ℝ) : atom a 25 = atom a 5 * (atom a 5) := by
  rw [show (25:ℕ) = 5*5 by decide, atomMul]
private theorem decomp50 (a : ℝ) : atom a 50 = atom a 2 * (atom a 5 * (atom a 5)) := by
  rw [show (50:ℕ) = 2*25 by decide, atomMul,decomp25]
private theorem decomp100 (a : ℝ) : atom a 100 = atom a 2 * (atom a 2 * (atom a 5 * (atom a 5))) := by
  rw [show (100:ℕ) = 2*50 by decide, atomMul,decomp50]
private theorem decomp75 (a : ℝ) : atom a 75 = atom a 3 * (atom a 5 * (atom a 5)) := by
  rw [show (75:ℕ) = 3*25 by decide, atomMul,decomp25]
private theorem decomp150 (a : ℝ) : atom a 150 = atom a 2 * (atom a 3 * (atom a 5 * (atom a 5))) := by
  rw [show (150:ℕ) = 2*75 by decide, atomMul,decomp75]
private theorem decomp200 (a : ℝ) : atom a 200 = atom a 2 * (atom a 2 * (atom a 2 * (atom a 5 * (atom a 5)))) := by
  rw [show (200:ℕ) = 2*100 by decide, atomMul,decomp100]
private theorem decomp225 (a : ℝ) : atom a 225 = atom a 3 * (atom a 3 * (atom a 5 * (atom a 5))) := by
  rw [show (225:ℕ) = 3*75 by decide, atomMul,decomp75]
private theorem decomp300 (a : ℝ) : atom a 300 = atom a 2 * (atom a 2 * (atom a 3 * (atom a 5 * (atom a 5)))) := by
  rw [show (300:ℕ) = 2*150 by decide, atomMul,decomp150]
private theorem decomp400 (a : ℝ) : atom a 400 = atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 5 * (atom a 5))))) := by
  rw [show (400:ℕ) = 2*200 by decide, atomMul,decomp200]
private theorem decomp450 (a : ℝ) : atom a 450 = atom a 2 * (atom a 3 * (atom a 3 * (atom a 5 * (atom a 5)))) := by
  rw [show (450:ℕ) = 2*225 by decide, atomMul,decomp225]
private theorem decomp600 (a : ℝ) : atom a 600 = atom a 2 * (atom a 2 * (atom a 2 * (atom a 3 * (atom a 5 * (atom a 5))))) := by
  rw [show (600:ℕ) = 2*300 by decide, atomMul,decomp300]
private theorem decomp800 (a : ℝ) : atom a 800 = atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 5 * (atom a 5)))))) := by
  rw [show (800:ℕ) = 2*400 by decide, atomMul,decomp400]
private theorem decomp900 (a : ℝ) : atom a 900 = atom a 2 * (atom a 2 * (atom a 3 * (atom a 3 * (atom a 5 * (atom a 5))))) := by
  rw [show (900:ℕ) = 2*450 by decide, atomMul,decomp450]
private theorem decomp1200 (a : ℝ) : atom a 1200 = atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 3 * (atom a 5 * (atom a 5)))))) := by
  rw [show (1200:ℕ) = 2*600 by decide, atomMul,decomp600]
private theorem decomp1800 (a : ℝ) : atom a 1800 = atom a 2 * (atom a 2 * (atom a 2 * (atom a 3 * (atom a 3 * (atom a 5 * (atom a 5)))))) := by
  rw [show (1800:ℕ) = 2*900 by decide, atomMul,decomp900]
private theorem decomp2400 (a : ℝ) : atom a 2400 = atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 3 * (atom a 5 * (atom a 5))))))) := by
  rw [show (2400:ℕ) = 2*1200 by decide, atomMul,decomp1200]
private theorem decomp3600 (a : ℝ) : atom a 3600 = atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 3 * (atom a 3 * (atom a 5 * (atom a 5))))))) := by
  rw [show (3600:ℕ) = 2*1800 by decide, atomMul,decomp1800]
theorem identity (a : ℝ) :
    12*obs 4 a - old 4 a*inc 4 a = 4*(total a rows) := by
  simp only [obs,old,inc,Study03.total,Study03.off,Fin.sum_univ_succ]
  norm_num [kernel,aaDen]
  simp only [rows,total,decomp4, decomp6, decomp10, decomp12, decomp15, decomp20, decomp100, decomp150, decomp200, decomp225, decomp300, decomp400, decomp450, decomp600, decomp800, decomp900, decomp1200, decomp1800, decomp2400, decomp3600]
  push_cast
  ring
theorem score5 {a : ℝ} (ha : 0 < a) : 1 < nScore a 5 := by
  have ht := certified test ha
  rw [above (by decide : 4 ≤ 5) a]
  norm_num
  linarith only [identity a, ht]
#print axioms score5
end Direct5
