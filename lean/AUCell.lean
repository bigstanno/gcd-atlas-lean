import AUMass
import AUBMain
noncomputable section
namespace Pairing.Work.Growth
open Finset Board Filter
open scoped Topology
set_option maxHeartbeats 3000000
variable {m n p q : ℕ} {a : ℝ}

variable {d i j x y : ℕ}

def auB (d n : ℕ) : ℝ := ((Nat.gcd d n : ℝ)^2 / (d*n)) ^ (2/3:ℝ)
def auR (x n : ℕ) : ℝ := ((Nat.gcd x n : ℝ) / x) ^ (2/3:ℝ)

private theorem auGcd (hn : 0 < n) (d x : ℕ) :
    (Nat.gcd (d*x) n : ℝ) ≤ (Nat.gcd d n : ℝ) * Nat.gcd x n := by
  obtain ⟨u,v,du,dv,eq⟩ := exists_dvd_and_dvd_of_dvd_mul
    (Nat.gcd_dvd_left (d*x) n)
  have g := Nat.gcd_dvd_right (d*x) n
  rw [eq] at g ⊢
  have u1 := Nat.dvd_gcd du (dvd_trans (dvd_mul_right u v) g)
  have v1 := Nat.dvd_gcd dv (dvd_trans (dvd_mul_left v u) g)
  exact_mod_cast Nat.mul_le_mul (Nat.le_of_dvd (Nat.gcd_pos_of_pos_right _ hn) u1)
    (Nat.le_of_dvd (Nat.gcd_pos_of_pos_right _ hn) v1)

private theorem auCellEq (i j m : ℕ) :
    Arrival.kernel 1 i j * (Arrival.kernel 1 i m * Arrival.kernel 1 j m) =
    (((Nat.gcd (i+1) (j+1):ℝ) * (Nat.gcd (i+1) (m+1):ℝ) * Nat.gcd (j+1) (m+1)) /
      ((↑(i+1:ℕ):ℝ) * ↑(j+1:ℕ) * ↑(m+1:ℕ)))^2 := by
  rw [Study03.kernelValue,Study03.kernelValue,Study03.kernelValue,
    ← Arrival.castSize,← Arrival.castSize,← Arrival.castSize]
  rw [div_pow]
  field_simp

private theorem auCellBase (hn : 0 < n) (hd : 0 < d) (hx : 0 < x) (hy : 0 < y) :
    (d:ℝ) * Nat.gcd (d*x) n * Nat.gcd (d*y) n /
      ((↑(d*x:ℕ):ℝ) * ↑(d*y:ℕ) * n) ≤
    ((Nat.gcd d n:ℝ)^2 / (d*n)) * ((Nat.gcd x n:ℝ) / x) * ((Nat.gcd y n:ℝ) / y) := by
  refine (div_le_div_of_nonneg_right
    (mul_le_mul (mul_le_mul_of_nonneg_left (auGcd hn d x) (Nat.cast_nonneg d))
      (auGcd hn d y) (by positivity) (by positivity)) (by positivity)).trans_eq ?_
  push_cast
  field_simp

theorem auCell (k : Fin m × Fin m) (mn : m+1=n)
    (hk : Nat.gcd (k.1.val+1) (k.2.val+1) = d)
    (e : k.1.val+1 = d*x) (f : k.2.val+1 = d*y) :
    aeW (1/3) k * aeV (1/3) k ≤ auB d n * auR x n * auR y n := by
  have dp : 0 < d := by rw [← hk]; exact Nat.gcd_pos_of_pos_left _ (by omega)
  have xp : 0 < x := Nat.pos_of_ne_zero (fun h => by rw [h,mul_zero] at e; omega)
  have yp : 0 < y := Nat.pos_of_ne_zero (fun h => by rw [h,mul_zero] at f; omega)
  rw [aeW,aeV,Halves.power (1/3),Halves.power (1/3),Halves.power (1/3),
      ← Real.mul_rpow (Study03.kn _ _).le (Study03.kn _ _).le,
      ← Real.mul_rpow (Study03.kn _ _).le (mul_pos (Study03.kn _ _) (Study03.kn _ _)).le,
      auCellEq, hk,mn,e,f,← Real.rpow_natCast_mul (by positivity),
      show (↑(2:ℕ):ℝ) * (1/3) = 2/3 by norm_num]
  unfold auB auR
  rw [← Real.mul_rpow (by positivity) (by positivity),
      ← Real.mul_rpow (by positivity) (by positivity)]
  exact Real.rpow_le_rpow (by positivity) (auCellBase (by omega) dp xp yp) (by norm_num)

#print axioms auCell

end Pairing.Work.Growth
