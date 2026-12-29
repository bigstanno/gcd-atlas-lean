import AVBSeries
import Mathlib.NumberTheory.LSeries.RiemannZeta

noncomputable section
namespace Pairing.Work.Growth
open Finset Board Filter
open scoped Topology
set_option maxHeartbeats 1800000
variable {q k d h m : ℕ}

/-- Unmodified Dirichlet weight and real zeta sums. All three terms
at zero vanish, so the index set may include 0. -/
def avbF (d : ℕ) := afJ (1/3) d / (d:ℝ)^2

def avbZ (s : ℝ) := ∑' n : ℕ, 1 / (n:ℝ)^s

theorem avbZEq {s : ℝ} (hs : 1 < s) : avbZ s = (riemannZeta (s:ℂ)).re := by
  have eq : (avbZ s : ℂ) = riemannZeta (s:ℂ) := by
    rw [avbZ, Complex.ofReal_tsum,
      zeta_eq_tsum_one_div_nat_cpow (s:=(s:ℂ)) (by simpa using hs)]
    refine tsum_congr fun n => ?_
    rw [Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_cpow (by positivity),
      Complex.ofReal_natCast]
  rw [← eq,Complex.ofReal_re]

private theorem avbCancel (hd : 0 < d) :
    (d:ℝ)^(2/3:ℝ) / (d:ℝ)^2 = 1 / (d:ℝ)^(4/3:ℝ) := by
  apply (div_eq_div_iff (by positivity) (by positivity)).mpr
  rw [← Real.rpow_add (by positivity),show (2:ℝ)/3+4/3=2 by ring,Real.rpow_two,one_mul]

theorem avbFSummable : Summable avbF := by
  refine Summable.of_norm_bounded (Real.summable_one_div_nat_rpow.mpr
    (by norm_num : (1:ℝ) < 4/3)) fun d => ?_
  rcases eq_or_ne d 0 with rfl|hd
  · simp [avbF]
  have dp := Nat.pos_of_ne_zero hd
  have := afJPos (by norm_num : (0:ℝ) < 1/3) dp
  rw [avbF,Real.norm_of_nonneg (by positivity),← avbCancel dp]
  exact div_le_div_of_nonneg_right (avbJordanBound dp) (by positivity)

private def avbZ2 (d : ℕ) := 1 / (d:ℝ)^2

private theorem avbZ2Sum : HasSum avbZ2 (avbZ 2) := by
  have h := (Real.summable_one_div_nat_rpow.mpr (by norm_num : (1:ℝ) < 2)).hasSum
  unfold avbZ2 avbZ
  simp only [Real.rpow_two] at h ⊢
  exact h

open Set in
private theorem avbConvolution (n : ℕ) :
    (∑' b : (fun t : ℕ × ℕ => t.1*t.2) ⁻¹' {n}, avbF b.val.1 * avbZ2 b.val.2) =
      1 / (n:ℝ)^(4/3:ℝ) := by
  rcases eq_or_ne n 0 with rfl|hn
  · have z (b : (fun t : ℕ × ℕ => t.1*t.2) ⁻¹' {(0:ℕ)}) :
        avbF b.val.1 * avbZ2 b.val.2 = 0 := by
      obtain ⟨⟨i,j⟩,h⟩ := b
      change i*j=0 at h
      rcases Nat.mul_eq_zero.mp h with rfl|rfl <;> simp [avbF,avbZ2]
    simp [z]
  rw [show (fun t : ℕ × ℕ => t.1*t.2) ⁻¹' {n} = n.divisorsAntidiagonal by ext; simp [hn],
    Finset.tsum_subtype' n.divisorsAntidiagonal (fun p => avbF p.1 * avbZ2 p.2)]
  calc
    _ = ∑ p ∈ n.divisorsAntidiagonal, afJ (1/3) p.1 / (n:ℝ)^2 := by
      refine sum_congr rfl fun p hp => ?_
      rw [avbF,avbZ2,div_mul_div_comm,mul_one,← mul_pow,
        ← Nat.cast_mul,(Nat.mem_divisorsAntidiagonal.mp hp).1]
    _ = _ := by
      rw [← sum_div, Nat.sum_divisorsAntidiagonal (fun i _ => afJ (1/3) i),
        afJSum (by norm_num : (0:ℝ) < 1/3) (Nat.pos_of_ne_zero hn),
        show (2:ℝ)*(1/3)=2/3 by ring]
      exact avbCancel (Nat.pos_of_ne_zero hn)

/-- The full Jordan Dirichlet series is a quotient of zeta values.
Group the absolutely summable product with ζ(2) by the index product. -/
theorem avbFZeta :
    (∑' d, avbF d) = avbZ (4/3) / avbZ 2 := by
  have pos : 0 < avbZ 2 := by
    rw [← avbZ2Sum.tsum_eq]
    exact lt_of_lt_of_le (by norm_num [avbZ2] : 0 < avbZ2 1)
      (avbZ2Sum.summable.le_tsum 1 (fun d _ => by unfold avbZ2; positivity))
  have h := (avbFSummable.hasSum.mul avbZ2Sum
    (summable_mul_of_summable_norm avbFSummable.norm avbZ2Sum.summable.norm)).tsum_fiberwise
      (fun t : ℕ × ℕ => t.1*t.2)
  simp only [avbConvolution] at h
  exact (eq_div_iff pos.ne').mpr h.tsum_eq.symm

#print axioms avbZEq
#print axioms avbFSummable
#print axioms avbFZeta
end Pairing.Work.Growth
