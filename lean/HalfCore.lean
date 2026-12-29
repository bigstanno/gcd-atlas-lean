import Family03
import HalfTests
open Atlas Arrival Filter Set Study03
open scoped Topology
noncomputable section
namespace Halves
set_option maxHeartbeats 3200000

def s : ℝ := 3/2
def V (m i : ℕ) := kernel s i m
def observed (m : ℕ) := quad s m (fun i => V m i * powN i s)
def expected (m : ℕ) := edges s m / (m:ℝ) * (cross m (V m) / ((m:ℝ)-1))
def verdict (n : ℕ) : Prop :=
  if rev n then observed (n-1) < expected (n-1) else expected (n-1) < observed (n-1)
lemma power (a : ℝ) (i j : ℕ) : kernel a i j = kernel 1 i j ^ a := by
  rw [kernelValue,Real.div_rpow (by positivity) (by have := sizePos i;have := sizePos j;positivity),
    Real.mul_rpow (sizePos i).le (sizePos j).le,← Real.rpow_natCast_mul (by positivity)]
  unfold kernel geom powN size
  rw [Real.rpow_neg (by positivity : (0:ℝ)≤ i+1),Real.rpow_neg (by positivity : (0:ℝ)≤ j+1)]
  push_cast
  rw [div_eq_mul_inv,mul_inv,mul_comm]
lemma sqK (i j : ℕ) : kernel s i j ^ 2 = kernel 1 i j ^ 3 := by
  rw [power,← Real.rpow_mul_natCast (kn i j).le,show s * (↑(2:ℕ):ℝ)=↑(3:ℕ) by norm_num [s],Real.rpow_natCast]
lemma kp (i j : ℕ) : 0<kernel s i j := by rw [power];exact Real.rpow_pos_of_pos (kn _ _) _
lemma edges_eq (m : ℕ) : edges s m = Study03.pairs m (kernel s) := by
  unfold edges Study03.pairs
  rw [two_mul]
  conv_lhs => rhs; rw [Finset.sum_comm]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  have sym : kernel s j i = kernel s i j := by unfold kernel geom;rw [Nat.gcd_comm,mul_comm (powN j s)]
  rw [sym]
  split_ifs <;> first | ring1 | omega

lemma observed_eq (m : ℕ) : observed m =
    Study03.pairs m (fun i j => kernel s i j * V m i * V m j) := by
  unfold observed Study03.pairs quad
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  unfold kernel
  split <;> ring


end Halves
