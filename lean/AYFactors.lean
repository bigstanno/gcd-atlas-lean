import AYOrder
noncomputable section
namespace Seven
open Real
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
theorem atomMul (a : ℝ) (d e : ℕ) : atom a (d*e) = atom a d * atom a e := by
  rw [atom,Nat.cast_mul,mul_inv, mul_rpow (by positivity) (by positivity)]
  rfl
theorem atomOne (a : ℝ) : atom a 1 = 1 := by simp [atom]
theorem atom4 (a : ℝ) : atom a 4 = atom a 2 * (atom a 2) := by
  rw [show (4:ℕ) = 2*2 by decide, atomMul]
theorem atom6 (a : ℝ) : atom a 6 = atom a 2 * (atom a 3) := by
  rw [show (6:ℕ) = 2*3 by decide, atomMul]
theorem atom8 (a : ℝ) : atom a 8 = atom a 2 * (atom a 2 * (atom a 2)) := by
  rw [show (8:ℕ) = 2*4 by decide, atomMul,atom4]
theorem atom9 (a : ℝ) : atom a 9 = atom a 3 * (atom a 3) := by
  rw [show (9:ℕ) = 3*3 by decide, atomMul]
theorem atom10 (a : ℝ) : atom a 10 = atom a 2 * (atom a 5) := by
  rw [show (10:ℕ) = 2*5 by decide, atomMul]
theorem atom12 (a : ℝ) : atom a 12 = atom a 2 * (atom a 2 * (atom a 3)) := by
  rw [show (12:ℕ) = 2*6 by decide, atomMul,atom6]
theorem atom14 (a : ℝ) : atom a 14 = atom a 2 * (atom a 7) := by
  rw [show (14:ℕ) = 2*7 by decide, atomMul]
theorem atom15 (a : ℝ) : atom a 15 = atom a 3 * (atom a 5) := by
  rw [show (15:ℕ) = 3*5 by decide, atomMul]
theorem atom16 (a : ℝ) : atom a 16 = atom a 2 * (atom a 2 * (atom a 2 * (atom a 2))) := by
  rw [show (16:ℕ) = 2*8 by decide, atomMul,atom8]
theorem atom18 (a : ℝ) : atom a 18 = atom a 2 * (atom a 3 * (atom a 3)) := by
  rw [show (18:ℕ) = 2*9 by decide, atomMul,atom9]
theorem atom20 (a : ℝ) : atom a 20 = atom a 2 * (atom a 2 * (atom a 5)) := by
  rw [show (20:ℕ) = 2*10 by decide, atomMul,atom10]
theorem atom21 (a : ℝ) : atom a 21 = atom a 3 * (atom a 7) := by
  rw [show (21:ℕ) = 3*7 by decide, atomMul]
theorem atom24 (a : ℝ) : atom a 24 = atom a 2 * (atom a 2 * (atom a 2 * (atom a 3))) := by
  rw [show (24:ℕ) = 2*12 by decide, atomMul,atom12]
theorem atom25 (a : ℝ) : atom a 25 = atom a 5 * (atom a 5) := by
  rw [show (25:ℕ) = 5*5 by decide, atomMul]
theorem atom27 (a : ℝ) : atom a 27 = atom a 3 * (atom a 3 * (atom a 3)) := by
  rw [show (27:ℕ) = 3*9 by decide, atomMul,atom9]
theorem atom28 (a : ℝ) : atom a 28 = atom a 2 * (atom a 2 * (atom a 7)) := by
  rw [show (28:ℕ) = 2*14 by decide, atomMul,atom14]
theorem atom30 (a : ℝ) : atom a 30 = atom a 2 * (atom a 3 * (atom a 5)) := by
  rw [show (30:ℕ) = 2*15 by decide, atomMul,atom15]
theorem atom32 (a : ℝ) : atom a 32 = atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 2)))) := by
  rw [show (32:ℕ) = 2*16 by decide, atomMul,atom16]
theorem atom35 (a : ℝ) : atom a 35 = atom a 5 * (atom a 7) := by
  rw [show (35:ℕ) = 5*7 by decide, atomMul]
theorem atom36 (a : ℝ) : atom a 36 = atom a 2 * (atom a 2 * (atom a 3 * (atom a 3))) := by
  rw [show (36:ℕ) = 2*18 by decide, atomMul,atom18]
theorem atom40 (a : ℝ) : atom a 40 = atom a 2 * (atom a 2 * (atom a 2 * (atom a 5))) := by
  rw [show (40:ℕ) = 2*20 by decide, atomMul,atom20]
theorem atom42 (a : ℝ) : atom a 42 = atom a 2 * (atom a 3 * (atom a 7)) := by
  rw [show (42:ℕ) = 2*21 by decide, atomMul,atom21]
theorem atom45 (a : ℝ) : atom a 45 = atom a 3 * (atom a 3 * (atom a 5)) := by
  rw [show (45:ℕ) = 3*15 by decide, atomMul,atom15]
theorem atom48 (a : ℝ) : atom a 48 = atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 3)))) := by
  rw [show (48:ℕ) = 2*24 by decide, atomMul,atom24]
theorem atom50 (a : ℝ) : atom a 50 = atom a 2 * (atom a 5 * (atom a 5)) := by
  rw [show (50:ℕ) = 2*25 by decide, atomMul,atom25]
theorem atom54 (a : ℝ) : atom a 54 = atom a 2 * (atom a 3 * (atom a 3 * (atom a 3))) := by
  rw [show (54:ℕ) = 2*27 by decide, atomMul,atom27]
theorem atom60 (a : ℝ) : atom a 60 = atom a 2 * (atom a 2 * (atom a 3 * (atom a 5))) := by
  rw [show (60:ℕ) = 2*30 by decide, atomMul,atom30]
theorem atom64 (a : ℝ) : atom a 64 = atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 2))))) := by
  rw [show (64:ℕ) = 2*32 by decide, atomMul,atom32]
theorem atom72 (a : ℝ) : atom a 72 = atom a 2 * (atom a 2 * (atom a 2 * (atom a 3 * (atom a 3)))) := by
  rw [show (72:ℕ) = 2*36 by decide, atomMul,atom36]
theorem atom75 (a : ℝ) : atom a 75 = atom a 3 * (atom a 5 * (atom a 5)) := by
  rw [show (75:ℕ) = 3*25 by decide, atomMul,atom25]
theorem atom80 (a : ℝ) : atom a 80 = atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 5)))) := by
  rw [show (80:ℕ) = 2*40 by decide, atomMul,atom40]
theorem atom81 (a : ℝ) : atom a 81 = atom a 3 * (atom a 3 * (atom a 3 * (atom a 3))) := by
  rw [show (81:ℕ) = 3*27 by decide, atomMul,atom27]
theorem atom90 (a : ℝ) : atom a 90 = atom a 2 * (atom a 3 * (atom a 3 * (atom a 5))) := by
  rw [show (90:ℕ) = 2*45 by decide, atomMul,atom45]
theorem atom96 (a : ℝ) : atom a 96 = atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 3))))) := by
  rw [show (96:ℕ) = 2*48 by decide, atomMul,atom48]
theorem atom100 (a : ℝ) : atom a 100 = atom a 2 * (atom a 2 * (atom a 5 * (atom a 5))) := by
  rw [show (100:ℕ) = 2*50 by decide, atomMul,atom50]
theorem atom108 (a : ℝ) : atom a 108 = atom a 2 * (atom a 2 * (atom a 3 * (atom a 3 * (atom a 3)))) := by
  rw [show (108:ℕ) = 2*54 by decide, atomMul,atom54]
theorem atom120 (a : ℝ) : atom a 120 = atom a 2 * (atom a 2 * (atom a 2 * (atom a 3 * (atom a 5)))) := by
  rw [show (120:ℕ) = 2*60 by decide, atomMul,atom60]
theorem atom135 (a : ℝ) : atom a 135 = atom a 3 * (atom a 3 * (atom a 3 * (atom a 5))) := by
  rw [show (135:ℕ) = 3*45 by decide, atomMul,atom45]
theorem atom144 (a : ℝ) : atom a 144 = atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 3 * (atom a 3))))) := by
  rw [show (144:ℕ) = 2*72 by decide, atomMul,atom72]
theorem atom150 (a : ℝ) : atom a 150 = atom a 2 * (atom a 3 * (atom a 5 * (atom a 5))) := by
  rw [show (150:ℕ) = 2*75 by decide, atomMul,atom75]
theorem atom160 (a : ℝ) : atom a 160 = atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 5))))) := by
  rw [show (160:ℕ) = 2*80 by decide, atomMul,atom80]
theorem atom162 (a : ℝ) : atom a 162 = atom a 2 * (atom a 3 * (atom a 3 * (atom a 3 * (atom a 3)))) := by
  rw [show (162:ℕ) = 2*81 by decide, atomMul,atom81]
theorem atom180 (a : ℝ) : atom a 180 = atom a 2 * (atom a 2 * (atom a 3 * (atom a 3 * (atom a 5)))) := by
  rw [show (180:ℕ) = 2*90 by decide, atomMul,atom90]
theorem atom192 (a : ℝ) : atom a 192 = atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 3)))))) := by
  rw [show (192:ℕ) = 2*96 by decide, atomMul,atom96]
theorem atom200 (a : ℝ) : atom a 200 = atom a 2 * (atom a 2 * (atom a 2 * (atom a 5 * (atom a 5)))) := by
  rw [show (200:ℕ) = 2*100 by decide, atomMul,atom100]
theorem atom216 (a : ℝ) : atom a 216 = atom a 2 * (atom a 2 * (atom a 2 * (atom a 3 * (atom a 3 * (atom a 3))))) := by
  rw [show (216:ℕ) = 2*108 by decide, atomMul,atom108]
theorem atom225 (a : ℝ) : atom a 225 = atom a 3 * (atom a 3 * (atom a 5 * (atom a 5))) := by
  rw [show (225:ℕ) = 3*75 by decide, atomMul,atom75]
theorem atom240 (a : ℝ) : atom a 240 = atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 3 * (atom a 5))))) := by
  rw [show (240:ℕ) = 2*120 by decide, atomMul,atom120]
theorem atom270 (a : ℝ) : atom a 270 = atom a 2 * (atom a 3 * (atom a 3 * (atom a 3 * (atom a 5)))) := by
  rw [show (270:ℕ) = 2*135 by decide, atomMul,atom135]
theorem atom288 (a : ℝ) : atom a 288 = atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 3 * (atom a 3)))))) := by
  rw [show (288:ℕ) = 2*144 by decide, atomMul,atom144]
theorem atom300 (a : ℝ) : atom a 300 = atom a 2 * (atom a 2 * (atom a 3 * (atom a 5 * (atom a 5)))) := by
  rw [show (300:ℕ) = 2*150 by decide, atomMul,atom150]
theorem atom324 (a : ℝ) : atom a 324 = atom a 2 * (atom a 2 * (atom a 3 * (atom a 3 * (atom a 3 * (atom a 3))))) := by
  rw [show (324:ℕ) = 2*162 by decide, atomMul,atom162]
theorem atom360 (a : ℝ) : atom a 360 = atom a 2 * (atom a 2 * (atom a 2 * (atom a 3 * (atom a 3 * (atom a 5))))) := by
  rw [show (360:ℕ) = 2*180 by decide, atomMul,atom180]
theorem atom400 (a : ℝ) : atom a 400 = atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 5 * (atom a 5))))) := by
  rw [show (400:ℕ) = 2*200 by decide, atomMul,atom200]
theorem atom432 (a : ℝ) : atom a 432 = atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 3 * (atom a 3 * (atom a 3)))))) := by
  rw [show (432:ℕ) = 2*216 by decide, atomMul,atom216]
theorem atom450 (a : ℝ) : atom a 450 = atom a 2 * (atom a 3 * (atom a 3 * (atom a 5 * (atom a 5)))) := by
  rw [show (450:ℕ) = 2*225 by decide, atomMul,atom225]
theorem atom480 (a : ℝ) : atom a 480 = atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 3 * (atom a 5)))))) := by
  rw [show (480:ℕ) = 2*240 by decide, atomMul,atom240]
theorem atom540 (a : ℝ) : atom a 540 = atom a 2 * (atom a 2 * (atom a 3 * (atom a 3 * (atom a 3 * (atom a 5))))) := by
  rw [show (540:ℕ) = 2*270 by decide, atomMul,atom270]
theorem atom576 (a : ℝ) : atom a 576 = atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 3 * (atom a 3))))))) := by
  rw [show (576:ℕ) = 2*288 by decide, atomMul,atom288]
theorem atom600 (a : ℝ) : atom a 600 = atom a 2 * (atom a 2 * (atom a 2 * (atom a 3 * (atom a 5 * (atom a 5))))) := by
  rw [show (600:ℕ) = 2*300 by decide, atomMul,atom300]
theorem atom720 (a : ℝ) : atom a 720 = atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 3 * (atom a 3 * (atom a 5)))))) := by
  rw [show (720:ℕ) = 2*360 by decide, atomMul,atom360]
theorem atom900 (a : ℝ) : atom a 900 = atom a 2 * (atom a 2 * (atom a 3 * (atom a 3 * (atom a 5 * (atom a 5))))) := by
  rw [show (900:ℕ) = 2*450 by decide, atomMul,atom450]
end Seven
