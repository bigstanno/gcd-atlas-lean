import AYGaps
noncomputable section
namespace Seven
open Pairing.Work.Growth Pairing.Board Finset
set_option maxHeartbeats 4200000
set_option maxRecDepth 14000

theorem kernel (a : ℝ) (i j : ℕ) :
    Arrival.kernel a i j = atom a (aaDen i j) := by
  rw [Halves.power,Study03.kernelValue]
  have eq : (aaDen i j : ℝ) * (Nat.gcd (i+1) (j+1) : ℝ)^2 =
      (↑(i+1 : ℕ) : ℝ) * ↑(j+1 : ℕ) := by
    have d : (Nat.gcd (i+1) (j+1))^2 ∣ (i+1)*(j+1) := by
      rw [sq]; exact Nat.mul_dvd_mul (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right _ _)
    exact_mod_cast Nat.div_mul_cancel d
  have pos := Nat.gcd_pos_of_pos_left (j+1) (Nat.succ_pos i)
  rw [← Arrival.castSize,← Arrival.castSize,← eq,
    mul_comm (aaDen i j : ℝ),← div_div,div_self (by positivity),one_div]
  rfl

def old (m : ℕ) (a : ℝ) := Study03.total (fun i j : Fin m => Arrival.kernel a i j)
def inc (m : ℕ) (a : ℝ) := Study03.total (fun i j : Fin m => Arrival.kernel a i m * Arrival.kernel a j m)
def obs (m : ℕ) (a : ℝ) := Study03.total (fun i j : Fin m =>
  Arrival.kernel a i j * (Arrival.kernel a i m * Arrival.kernel a j m))

theorem above {n : ℕ} (hn : 4 ≤ n) (a : ℝ) :
    1 < nScore a n ↔ old (n-1) a * inc (n-1) a <
        ((n:ℝ)-1)*((n:ℝ)-2)*obs (n-1) a := by
  obtain ⟨leg,edge⟩ := pWeightsPos a hn
  rw [pIdentity a hn,lt_div_iff₀ edge,one_mul,lt_div_iff₀ leg,div_mul_eq_mul_div,
      div_lt_iff₀ (aePop (show 2 ≤ n-1 by omega))]
  unfold old inc obs
  simp only [Nat.cast_sub (show 1 ≤ n by omega),Nat.cast_one]
  rw [show (n:ℝ)-1-1 = n-2 by ring,mul_comm (Study03.total _) (((n:ℝ)-1)*(n-2))] 

open PrimeEndpoint.Switch

def term2 (a : ℝ) := (1-atom a 2 ^ 2) * (30*atom a 2 ^ 2*X 3 (2*a) - X 6 a*X 3 a)
def term3 (a : ℝ) := (1-atom a 3 ^ 2) * (30*atom a 3 ^ 2*X 2 (2*a) - X 6 a*X 2 a)

/-- Exact identity with all original ordered terms at n=7. -/
theorem original (a : ℝ) :
    30*obs 6 a - old 6 a*inc 6 a = (atom a 7)^2 * (unit a + term2 a + term3 a) := by
  simp only [obs,old,inc,Study03.total,Study03.off,Fin.sum_univ_succ]
  norm_num [kernel,aaDen]
  simp only [unit,term2,term3,expand6,expand3,expand2,atomTwo,atomOne,atom4,atom6,
    atom10,atom12,atom14,atom15,atom20,atom21,atom28,atom30,atom35,atom42]
  ring
#print axioms original
end Seven
