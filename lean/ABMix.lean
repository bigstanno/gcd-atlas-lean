import ABBase
noncomputable section
namespace Pairing.Work.Growth
open Finset ArithmeticFunction
open scoped ArithmeticFunction
set_option maxHeartbeats 2200000
set_option maxRecDepth 12000
variable {m : ℕ}

def abMix (s : Finset ℕ) (w : ℕ → ℝ) (i : ℕ) : ℝ :=
  ∑ d ∈ s, w d * abHit d i

theorem abSym (m : ℕ) (f g : ℕ → ℝ) : abCross m f g = abCross m g f := by
  unfold abCross
  simp_rw [show ∀ i, f i * g i = g i * f i from fun _ => mul_comm _ _]
  ring

theorem abMixRight (m : ℕ) (f : ℕ → ℝ) (s : Finset ℕ) (w : ℕ → ℝ) :
    abCross m f (abMix s w) = ∑ d ∈ s, w d * abCross m f (abHit d) := by
  unfold abCross abMix
  simp_rw [mul_sum]
  rw [sum_comm (s := range m) (t := s), sum_comm (s := range m) (t := s)]
  simp only [mul_sum, mul_sub, sum_sub_distrib]
  congr 1
  · refine sum_congr rfl fun d _ => sum_congr rfl fun i _ => ?_
    ring
  · refine sum_congr rfl fun d _ => sum_congr rfl fun i _ => ?_
    ring

theorem abMixHi (m : ℕ) (f : ℕ → ℝ) (s : Finset ℕ) (w : ℕ → ℝ)
    (hw : ∀ d, 0 ≤ w d) (B : ℝ) (h : ∀ d, abCross m f (abHit d) ≤ B) :
    abCross m f (abMix s w) ≤ (∑ d ∈ s, w d) * B := by
  rw [abMixRight, sum_mul]
  exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (h i) (hw i)

theorem abMixLo (m : ℕ) (s t : Finset ℕ) (w v : ℕ → ℝ)
    (hw : ∀ d, 0 ≤ w d) (hv : ∀ d, 0 ≤ v d)
    (hs : 2 ∈ s) (ht : 2 ∈ t)
    (h : ∀ d e, -(m:ℝ) ≤ abCross m (abHit d) (abHit e)) :
    w 2 * v 2 * abCross m (abHit 2) (abHit 2) -
      (∑ d ∈ s, w d) * (∑ e ∈ t, v e) * m ≤ abCross m (abMix s w) (abMix t v) := by
  have inner (e : ℕ) :
      abCross m (abMix s w) (abHit e) + (∑ d ∈ s, w d) * m =
        ∑ d ∈ s, w d * (abCross m (abHit e) (abHit d) + m) := by
    rw [abSym, abMixRight, sum_mul, ← sum_add_distrib]
    exact sum_congr rfl fun d _ => (mul_add _ _ _).symm
  have eq : abCross m (abMix s w) (abMix t v) + (∑ d ∈ s, w d) * (∑ e ∈ t, v e) * m =
      ∑ e ∈ t, v e * ∑ d ∈ s, w d * (abCross m (abHit e) (abHit d) + m) := by
    simp_rw [← inner, mul_add, sum_add_distrib, ← sum_mul]
    rw [abMixRight]
    ring
  rw [sub_le_iff_le_add, eq]
  have nn (e d : ℕ) := mul_nonneg (hw d) (neg_le_iff_add_nonneg.mp (h e d))
  refine le_trans ?_ (single_le_sum (f := fun e => v e *
    ∑ d ∈ s, w d * (abCross m (abHit e) (abHit d) + m))
    (fun e _ => mul_nonneg (hv e) (sum_nonneg fun d _ => nn e d)) ht)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (single_le_sum (f := fun d => w d *
    (abCross m (abHit 2) (abHit d) + m)) (fun d _ => nn 2 d) hs) (hv 2))
  linarith only [mul_nonneg (mul_nonneg (hw 2) (hv 2)) (Nat.cast_nonneg (α:=ℝ) m)]

theorem abExpand (m : ℕ) (f g h : ℕ → ℝ) :
    abCross m (fun i => (m:ℝ) * f i - 2 * g i) (fun i => f i - 2 * h i) =
    (m:ℝ) * abCross m f f - 2 * abCross m f g - 2 * m * abCross m f h +
    4 * abCross m g h := by
  rw [abSym m f g]
  unfold abCross
  have eq (i : ℕ) : ((m:ℝ)*f i - 2*g i) * (f i - 2*h i) =
      (m:ℝ)*(f i*f i) - 2*(g i*f i) - (2*m)*(f i*h i) + 4*(g i*h i) := by ring
  simp only [eq, sum_sub_distrib, sum_add_distrib, ← mul_sum]
  ring
end Pairing.Work.Growth
