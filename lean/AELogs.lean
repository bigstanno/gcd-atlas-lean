import AEAvg
noncomputable section
namespace Pairing.Work.Growth
open Finset
set_option maxHeartbeats 1800000
variable {m : ℕ}
def aeX (k : Fin m × Fin m) :=
  Real.log (Arrival.kernel 1 k.1 k.2) + 2*abLog m
def aeY (k : Fin m × Fin m) :=
  Real.log (Arrival.kernel 1 k.1 m) + Real.log (Arrival.kernel 1 k.2 m) + 4*abLog m
def aeT (m i : ℕ) := abLog m - abLog i

theorem aeLog (i j : ℕ) :
    Real.log (Arrival.kernel 1 i j) = 2 * abG i j - (abLog i + abLog j) := by
  have gp := Nat.gcd_pos_of_pos_left (j+1) (Nat.succ_pos i)
  have hi := Arrival.sizePos i
  have hj := Arrival.sizePos j
  rw [Study03.kernelValue, Real.log_div (by positivity) (mul_pos hi hj).ne',
    Real.log_pow, Real.log_mul hi.ne' hj.ne']
  simp only [abG,abLog,Arrival.size,Nat.cast_add,Nat.cast_one,Nat.cast_ofNat]

theorem aeXEq (k : Fin m × Fin m) :
    aeX k = aeT m k.1 + aeT m k.2 + 2*abG k.1 k.2 := by
  rw [aeX,aeLog,aeT,aeT]; ring

theorem aeYEq (k : Fin m × Fin m) :
    aeY k = aeT m k.1 + aeT m k.2 + 2*abG k.1 m + 2*abG k.2 m := by
  rw [aeY,aeLog,aeLog,aeT,aeT]; ring

private theorem aeTPos (i : Fin m) : 0 ≤ aeT m i := by
  apply sub_nonneg.mpr
  unfold abLog
  exact Real.log_le_log (by positivity) (by exact_mod_cast Nat.succ_le_succ i.isLt.le)

private theorem aeGPos (i j : ℕ) : 0 ≤ abG i j := by
  unfold abG
  exact Real.log_nonneg (by exact_mod_cast Nat.gcd_pos_of_pos_left (j+1) (Nat.succ_pos i))

theorem aeXPos (k : Fin m × Fin m) : 0 ≤ aeX k := by
  rw [aeXEq]
  linarith [aeTPos k.1,aeTPos k.2,aeGPos k.1 k.2]

theorem aeYPos (k : Fin m × Fin m) : 0 ≤ aeY k := by
  rw [aeYEq]
  linarith [aeTPos k.1,aeTPos k.2,aeGPos k.1 m,aeGPos k.2 m]

theorem aeAs (f : Fin m × Fin m → ℝ) :
    aeAvg (acPairs m) f = Study03.total (m:=m) (fun i j => f (i,j)) / ((m:ℝ)*(m-1)) :=
  aeTotal (fun i j => f (i,j))

theorem aeCovEq (hm : 2 ≤ m) : aeCov (acPairs m) aeX aeY = abC m := by
  unfold aeX aeY
  rw [aeShift (aeNE hm)]
  unfold aeCov
  simp only [aeAs,abC,aaCov,div_eq_mul_inv,mul_inv]
  ring

private theorem aeTangent (x c : ℝ) :
    Real.exp c * (x - c + 1) ≤ Real.exp x := by
  have h := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (x-c)) (Real.exp_pos c).le
  rwa [← Real.exp_add,show c+(x-c)=x by ring] at h

theorem aeJX (k : Fin m × Fin m) :
    Real.exp (aeX k / 8) ≤
      (1/4)*Real.exp (aeT m k.1 / 2) + (1/4)*Real.exp (aeT m k.2 / 2) +
      (1/2)*Real.exp (abG k.1 k.2 / 2) := by
  rw [aeXEq]
  generalize aeT m k.1 = a
  generalize aeT m k.2 = b
  generalize abG k.1 k.2 = c
  have h := fun x => aeTangent x ((a+b+2*c)/8)
  linarith only [h (a/2), h (b/2), h (c/2)]

theorem aeJY (k : Fin m × Fin m) :
    Real.exp (aeY k / 8) ≤
      (1/6)*Real.exp (3*aeT m k.1 / 4) + (1/6)*Real.exp (3*aeT m k.2 / 4) +
      (1/3)*Real.exp (3*abG k.1 m / 4) + (1/3)*Real.exp (3*abG k.2 m / 4) := by
  rw [aeYEq]
  generalize aeT m k.1 = a
  generalize aeT m k.2 = b
  generalize abG k.1 m = c
  generalize abG k.2 m = d
  have h := fun x => aeTangent x ((a+b+2*c+2*d)/8)
  linarith only [h (3*a/4), h (3*b/4),h (3*c/4),h (3*d/4)]

end Pairing.Work.Growth
