import Graph
import HalfPaper
import Result03

noncomputable section
namespace Pairing.Board
open Equiv
set_option maxHeartbeats 2400000

/-- Same ordered pairs and uniform shuffle as Study 03, with a real exponent.
The vertex labelled i in Arrival is the positive integer i+1. -/
def nShuffle (a : ℝ) (m : ℕ) : Perm (Fin m) → ℝ :=
  Study03.shuffled (fun i j => Arrival.kernel a i j)
    (fun i j => Arrival.kernel a i m * Arrival.kernel a j m)

def nScore (a : ℝ) (n : ℕ) : ℝ :=
  nShuffle a (n-1) 1 /
    ((∑ σ, nShuffle a (n-1) σ) / Fintype.card (Perm (Fin (n-1))))

theorem nStudy03 {n : ℕ} (hn : 4 ≤ n) : nScore 1 n = Study03.ratio n := by
  change Study03.shuffleQ (n-1) 1 /
    ((∑ σ, Study03.shuffleQ (n-1) σ) / _) = _
  rw [Study03.identityQ,Study03.averageQ (by omega),Study03.ratio]

theorem nHalves {n : ℕ} (hn : 4 ≤ n) : nScore (3/2) n = Halves.ratio n := by
  change Halves.shuffleQ (n-1) 1 /
    ((∑ σ, Halves.shuffleQ (n-1) σ) / _) = _
  rw [Halves.identityQ,Halves.averageQ (by omega),Halves.ratio]

theorem nKernel (a : ℝ) (i j : ℕ) :
    kernel a (i+1) (j+1) = Arrival.kernel a i j := by
  rw [Halves.power,Study03.kernelValue,kernel,Arrival.size,Arrival.size]
  push_cast
  rfl

/-- Scaling the incoming column multiplies every shuffled numerator,
including the identity, by the same square. -/
theorem nScale {p q : ℕ} (hp : 0 < p) (hq : 0 < q) (a : ℝ)
    (σ : Perm (Fin (m p q))) :
    shuffled (W p q a) (f p q a) σ =
      (((2:ℝ)*p)^a)^2 * nShuffle a (m p q) σ := by
  have last : m p q + 1 = 2 * (p*q) := by
    have := Nat.mul_pos hp hq
    unfold m
    omega
  have col (i : Fin (m p q)) :
      b p q a i = ((2:ℝ)*p)^a * Arrival.kernel a i (m p q) := by
    rw [b,← nKernel,last]
  unfold shuffled nShuffle Study03.shuffled
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases e : i = j
  · simp [off,Study03.off,e]
  · simp only [off,Study03.off,ite_eq_right e,ite_eq_right (σ.injective.ne e),W,f,col,nKernel]
    ring

/-- Exact identity for every real exponent, without a primality restriction. -/
theorem nBridge {p q : ℕ} (hp : 0 < p) (hq : 0 < q) (a : ℝ) :
    A p q a = nScore a (2*(p*q)) := by
  have c : (((2:ℝ)*p)^a)^2 ≠ 0 := by positivity
  unfold A score
  simp only [nScale hp hq,← Finset.mul_sum,mul_div_assoc]
  rw [← mul_div_assoc,mul_div_mul_left _ _ c]
  rfl

#print axioms nStudy03
#print axioms nHalves
#print axioms nKernel
#print axioms nScale
#print axioms nBridge
end Pairing.Board
