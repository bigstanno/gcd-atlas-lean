import ZConvex
import Mathlib.MeasureTheory.Integral.Bochner.Basic
noncomputable section
namespace Pairing.Work.Growth
open Board Finset Equiv Filter
open scoped Topology
set_option maxHeartbeats 3200000
set_option maxRecDepth 18000

open MeasureTheory

/-- A real integrable transform and its exact value. -/
def ZMoment (a : ℝ) (f : ℝ → ℝ) (v : ℝ) : Prop :=
  Integrable (fun t => Real.exp (a*t) * f t) ∧
    (∫ t : ℝ, Real.exp (a*t) * f t) = v

variable {a b c v w C : ℝ} {f g : ℝ → ℝ}

theorem zMomentSum {ι : Type} [Fintype ι] {F : ι → ℝ → ℝ} {V : ι → ℝ}
    (h : ∀ i, ZMoment a (F i) (V i)) :
    ZMoment a (fun t => ∑ i, F i t) (∑ i, V i) := by
  unfold ZMoment
  simp only [mul_sum]
  have hi : ∀ i ∈ (univ : Finset ι), Integrable (fun t => Real.exp (a*t)*F i t) :=
    fun i _ => (h i).1
  exact ⟨integrable_finsetSum _ hi, (integral_finsetSum _ hi).trans
    (sum_congr rfl fun i _ => (h i).2)⟩

theorem zMomentSub (hf : ZMoment a f v) (hg : ZMoment a g w) (c : ℝ) :
    ZMoment a (fun t => f t - g t / c) (v-w/c) := by
  unfold ZMoment
  simp only [mul_sub,← mul_div_assoc]
  refine ⟨hf.1.sub (hg.1.div_const c),?_⟩
  rw [integral_sub hf.1 (hg.1.div_const c), integral_div,hf.2,hg.2]

/-- A single sign change from positive to negative propagates positivity
of the transform to all earlier exponents, without locating its zeros. -/
theorem zEarlier (hf : ZMoment a f v) (hg : ZMoment b f w) (pos : 0 < w)
    (ab : a ≤ b) (left : ∀ t, t ≤ c → 0 ≤ f t) (right : ∀ t, c ≤ t → f t ≤ 0) :
    0 < v := by
  let k := Real.exp ((a-b)*c)
  have lower : (fun t => k*(Real.exp (b*t)*f t)) ≤ (fun t => Real.exp (a*t)*f t) := by
    intro t
    change Real.exp _ * (_ * f t) ≤ _
    rw [← mul_assoc,← Real.exp_add]
    rcases le_total t c with h|h
    · exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by nlinarith)) (left _ h)
    · exact mul_le_mul_of_nonpos_right (Real.exp_le_exp.mpr (by nlinarith)) (right _ h)
  have h := integral_mono (hg.1.const_mul k) hf.1 lower
  rw [integral_const_mul,hg.2,hf.2] at h
  exact lt_of_lt_of_le (mul_pos (Real.exp_pos _) pos) h

#print axioms zMomentSum
#print axioms zMomentSub
#print axioms zEarlier
end Pairing.Work.Growth
