import Mean03
import Large03
import Mathlib.NumberTheory.Divisors
open Atlas Arrival Filter Set
open scoped Topology
noncomputable section
namespace Study03
set_option maxHeartbeats 2400000

-- The arrival index is m+1. All old vertex indices are shifted down by one.
def V (m i : ℕ) := kernel 1 i m
def observed (m : ℕ) := quad 1 m (fun i => V m i * powN i 1)
def expected (m : ℕ) := edges 1 m / (m:ℝ) * (cross m (V m) / ((m:ℝ)-1))
def rev (n : ℕ) := 22 ≤ n ∧ 2 ∣ n ∧ Nat.Prime (n/2)
instance (n : ℕ) : Decidable (rev n) := by unfold rev; infer_instance
def verdict (n : ℕ) : Prop :=
  if rev n then observed (n-1) < expected (n-1) else expected (n-1) < observed (n-1)

theorem kernelValue (i j : ℕ) :
    kernel 1 i j = (Nat.gcd (i+1) (j+1):ℝ)^2 / (size i*size j) := by
  unfold kernel geom
  rw [inverse,inverse,mul_one,Real.rpow_two,div_eq_mul_inv,mul_inv,mul_comm]

lemma kn (i j : ℕ) : 0 < kernel 1 i j := by
  rw [kernelValue]
  have h := Nat.gcd_pos_of_pos_left (j+1) (Nat.succ_pos i)
  have a := sizePos i
  have b := sizePos j
  positivity

def pairs (m : ℕ) (f : ℕ → ℕ → ℝ) :=
  ∑ i ∈ Finset.range m, ∑ j ∈ Finset.range m, if i=j then 0 else f i j

lemma cross_eq (m : ℕ) (x : ℕ → ℝ) : cross m x = pairs m (fun i j => x i * x j) := by
  unfold cross pairs
  rw [sq,Finset.sum_mul,← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [Finset.mul_sum,← Finset.sum_ite_eq_of_mem _ i (fun _ => x i ^ 2) hi,← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases e : i=j <;> simp [e,sq]

lemma edges_eq (m : ℕ) : edges 1 m = pairs m (kernel 1) := by
  unfold edges pairs
  rw [two_mul]
  conv_lhs => rhs; rw [Finset.sum_comm]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  have sym : kernel 1 j i = kernel 1 i j := by rw [kernelValue,kernelValue,Nat.gcd_comm,mul_comm (size j)]
  rw [sym]
  split_ifs <;> first | ring1 | omega

lemma observed_eq (m : ℕ) : observed m =
    pairs m (fun i j => kernel 1 i j * V m i * V m j) := by
  unfold observed pairs quad
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  unfold kernel
  split <;> ring

theorem twice {p : ℕ} (hp : p.Prime) (h : 512 ≤ p) :
    observed (2*p-1) < expected (2*p-1) := by
  obtain ⟨q,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hp.ne_zero
  rw [show 2*q.succ-1=M q by unfold M;omega]
  have he : (M q:ℝ) - 1 = 2*(q:ℝ) := by unfold M; push_cast;ring
  unfold expected
  rw [he]
  exact large_twice_prime hp (by omega)

#print axioms twice
end Study03

