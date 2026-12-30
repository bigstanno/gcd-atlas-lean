import Thirteen
import AYFactors
import AYTables
noncomputable section
namespace Seven
open Real
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
open PrimeEndpoint.Switch Finset
def unit (a : ℝ) := 30*X 6 (2*a) - (X 6 a)^2
def loss2 (a : ℝ) := (1-atom a 2 ^ 2) * X 3 a * (X 6 a - 5*atom a 2 ^ 2*X 3 a)
def loss3 (a : ℝ) := (1-atom a 3 ^ 2) * X 2 a * (X 6 a - 15*atom a 3 ^ 2*X 2 a)
theorem atomTwo (a : ℝ) (d : ℕ) : atom (2*a) d = atom a d ^ 2 := by
  rw [atom,atom,mul_comm, rpow_mul (by positivity), rpow_two]
theorem expand2 (a : ℝ) : X 2 a = (atom a 1 + atom a 2)^2 - (atom (2*a) 1 + atom (2*a) 2) := by
  norm_num [X,atom,sum_range_succ]
theorem expand3 (a : ℝ) : X 3 a = (atom a 1 + atom a 2 + atom a 3)^2 - (atom (2*a) 1 + atom (2*a) 2 + atom (2*a) 3) := by
  norm_num [X,atom,sum_range_succ]
theorem expand6 (a : ℝ) : X 6 a = (atom a 1 + atom a 2 + atom a 3 + atom a 4 + atom a 5 + atom a 6)^2 - (atom (2*a) 1 + atom (2*a) 2 + atom (2*a) 3 + atom (2*a) 4 + atom (2*a) 5 + atom (2*a) 6) := by
  norm_num [X,atom,sum_range_succ]
theorem gap00 {a : ℝ} (ha : 0 < a) : 0 < 5*unit a := by
  have h := certified pass00 ha
  have e : 40 * total a rows00 = 5*unit a := by
    simp only [rows00,total,unit,expand6,atomTwo,atomOne,atom4,atom6,atom8,atom9,atom10,atom12,atom15,atom16,atom18,atom20,atom24,atom25,atom30,atom32,atom36,atom40,atom45,atom48,atom50,atom54,atom60,atom64,atom72,atom75,atom80,atom90,atom96,atom100,atom108,atom120,atom144,atom150,atom160,atom180,atom192,atom200,atom216,atom225,atom240,atom270,atom288,atom300,atom324,atom360,atom400,atom432,atom450,atom480,atom540,atom576,atom600,atom720,atom900]
    push_cast
    ring
  rw [← e]
  exact mul_pos (by norm_num) h
theorem gap10 {a : ℝ} (ha : 0 < a) : 0 < 5*unit a - 8*loss2 a := by
  have h := certified pass10 ha
  have e : 8 * total a rows10 = 5*unit a - 8*loss2 a := by
    simp only [rows10,total,unit,loss2,expand3,expand6,atomTwo,atomOne,atom4,atom6,atom8,atom9,atom10,atom12,atom15,atom16,atom18,atom20,atom24,atom25,atom30,atom32,atom36,atom40,atom45,atom48,atom50,atom54,atom60,atom64,atom72,atom75,atom80,atom90,atom96,atom100,atom108,atom120,atom144,atom150,atom160,atom180,atom192,atom200,atom216,atom225,atom240,atom270,atom288,atom300,atom324,atom360,atom400,atom432,atom450,atom480,atom540,atom576,atom600,atom720,atom900]
    push_cast
    ring
  rw [← e]
  exact mul_pos (by norm_num) h
theorem gap01 {a : ℝ} (ha : 0 < a) : 0 < 5*unit a - 8*loss3 a := by
  have h := certified pass01 ha
  have e : 8 * total a rows01 = 5*unit a - 8*loss3 a := by
    simp only [rows01,total,unit,loss3,expand2,expand6,atomTwo,atomOne,atom4,atom6,atom8,atom9,atom10,atom12,atom15,atom16,atom18,atom20,atom24,atom25,atom30,atom32,atom36,atom40,atom45,atom48,atom50,atom54,atom60,atom64,atom72,atom75,atom80,atom90,atom96,atom100,atom108,atom120,atom144,atom150,atom160,atom180,atom192,atom200,atom216,atom225,atom240,atom270,atom288,atom300,atom324,atom360,atom400,atom432,atom450,atom480,atom540,atom576,atom600,atom720,atom900]
    push_cast
    ring
  rw [← e]
  exact mul_pos (by norm_num) h
theorem gap11 {a : ℝ} (ha : 0 < a) : 0 < 5*unit a - 8*loss2 a - 8*loss3 a := by
  have h := certified pass11 ha
  have e : 8 * total a rows11 = 5*unit a - 8*loss2 a - 8*loss3 a := by
    simp only [rows11,total,unit,loss2,expand3,loss3,expand2,expand6,atomTwo,atomOne,atom4,atom6,atom8,atom9,atom10,atom12,atom15,atom16,atom18,atom20,atom24,atom25,atom30,atom32,atom36,atom40,atom45,atom48,atom50,atom54,atom60,atom64,atom72,atom75,atom80,atom90,atom96,atom100,atom108,atom120,atom144,atom150,atom160,atom180,atom192,atom200,atom216,atom225,atom240,atom270,atom288,atom300,atom324,atom360,atom400,atom432,atom450,atom480,atom540,atom576,atom600,atom720,atom900]
    push_cast
    ring
  rw [← e]
  exact mul_pos (by norm_num) h
end Seven
