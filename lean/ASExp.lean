import AEMeans
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Complex.ExponentialBounds

noncomputable section
namespace Pairing.Work.Growth
open Finset

private def asSlope (a x : ℝ) : ℝ := (Real.exp (a*x)-1)/a

private theorem asSlopeLo {a : ℝ} (ha : 0 < a) (x : ℝ) : x ≤ asSlope a x := by
  rw [asSlope, le_div_iff₀ ha]
  linarith [Real.add_one_le_exp (a*x)]

/-- A uniform majorant for the normalized exponential remainder.
Convexity bounds its derivative by a multiple of the larger exponential. -/
private theorem asSlopeHi {a x : ℝ} (ha : 0 < a) (ua : a ≤ 1/8) (hx : 0 ≤ x) :
    asSlope a x ≤ x + (64*a)*(Real.exp (x/8) + (-1)) + (-8*a)*x := by
  let f := fun y : ℝ => Real.exp (a*y) - 1 - a*y - (64*a^2)*(Real.exp (y/8)-1-y/8)
  have d (y : ℝ) : HasDerivAt f
      (Real.exp (a*y)*a - a - 64*a^2*(Real.exp (y/8)/8-1/8)) y := by
    unfold f
    convert ((((hasDerivAt_id' y).const_mul a).exp.sub_const 1).sub
        ((hasDerivAt_id' y).const_mul a)).sub
        (((((hasDerivAt_id' y).div_const 8).exp.sub_const 1).sub
          ((hasDerivAt_id' y).div_const 8)).const_mul (64*a^2)) using 1
    ring
  have anti : Antitone f := by
    apply antitone_of_deriv_nonpos (fun y => (d y).differentiableAt)
    intro y
    rw [(d y).deriv]
    have h := convexOn_exp.2 (Set.mem_univ (y/8)) (Set.mem_univ (0:ℝ))
      (show 0 ≤ 8*a by positivity) (show 0 ≤ 1-8*a by linarith) (by ring)
    simp only [smul_eq_mul,mul_zero,add_zero,Real.exp_zero,mul_one,
      show 8*a*(y/8)=a*y by ring] at h
    linarith only [mul_le_mul_of_nonneg_left h ha.le]
  have b := anti hx
  dsimp [f] at b
  rw [mul_zero, Real.exp_zero, zero_div, Real.exp_zero] at b
  rw [asSlope, div_le_iff₀ ha]
  linarith only [b]

variable {ι : Type} {s : Finset ι}

/-- Affine changes of both variables contribute the product of the two slopes. -/
private theorem asTransform (hs : s.Nonempty) (U V : ι → ℝ) (a : ℝ) :
    aeCov s (fun i => 1 + a * U i) (fun i => 1 + a * V i) = a^2 * aeCov s U V := by
  have eq : (fun i => (1 + a*U i)*(1+a*V i)) =
      fun i => 1 + a * U i + a * V i + a^2 * (U i*V i) := by
    funext i
    ring
  unfold aeCov
  rw [eq]
  simp only [aeAdd, aeScale, aeConst hs]
  ring

private theorem asFirst {M : ℝ} {X : ι → ℝ}
    (xe : aeAvg s (fun i => Real.exp (X i / 8)) ≤ M) : aeAvg s X ≤ 3*M := by
  have h1 : (8:ℝ)/3 ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  refine le_trans (aeMono (f := X) (g := fun i => 3 * Real.exp (X i/8)) ?_) ?_
  · intro i _
    have h := Real.add_one_le_exp (X i/8-1)
    rw [Real.exp_sub] at h
    linarith only [h, div_le_div_of_nonneg_left (Real.exp_pos (X i/8)).le
      (by norm_num) h1]
  · rw [aeScale]
    linarith only [xe]

private theorem asSlopeMeans (hs : s.Nonempty) {X : ι → ℝ} {M : ℝ}
    (xp : ∀ i ∈ s, 0 ≤ X i) (xe : aeAvg s (fun i => Real.exp (X i / 8)) ≤ M)
    {a : ℝ} (ha : 0 < a) (ua : a ≤ 1/8) :
    0 ≤ aeAvg s (fun i => asSlope a (X i)) ∧
    aeAvg s (fun i => asSlope a (X i)) ≤ aeAvg s X + 64*a*(M+(-1)) + (-8*a)*aeAvg s X := by
  constructor
  · rw [← aeConst hs 0]
    exact aeMono fun i hi => (xp i hi).trans (asSlopeLo ha _)
  · refine le_trans (aeMono (f := fun i => asSlope a (X i))
      (g := fun i => X i + 64*a*(Real.exp (X i/8)+(-1)) + (-8*a)*X i) fun i hi =>
      asSlopeHi ha ua (xp i hi)) ?_
    simp only [aeAdd,aeScale,aeConst hs]
    linarith only [mul_le_mul_of_nonneg_left xe ha.le]

private theorem asLoss {a M x y K : ℝ} (ha : 0 < a)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (x8 : x ≤ 8) (my : y ≤ 3*M)
    (H : 8*(64*(M-1)) ≤ K) (H' : 300*M ≤ K)
    (py : 0 ≤ 64*(M-1)-8*y)
    (budget : K*a + 100*(64*(M-1))*a^2 ≤ 1595/1000) :
    (x + 64*a*((41/16:ℝ)+(-1)) + (-8*a)*x) * (y + 64*a*(M+(-1)) + (-8*a)*y) ≤
      x*y + 1595/1000 := by
  have lin : 100*y + 64*(M-1)*x - 16*x*y ≤ K := by
    rcases le_total 0 (64*(M-1)-16*y) with h|h
    · linarith only [mul_nonneg (sub_nonneg.mpr x8) h,hy,H]
    · linarith only [mul_nonpos_of_nonneg_of_nonpos hx h,my,H']
  have quad : (100-8*x)*(64*(M-1)-8*y) ≤ 100*(64*(M-1)) :=
    mul_le_mul (by linarith) (by linarith) py (by norm_num)
  linarith only [mul_le_mul_of_nonneg_left lin ha.le,
    mul_le_mul_of_nonneg_left quad (sq_nonneg a),budget]

theorem asExpBudget {M K : ℝ} (hM : 2 ≤ M)
    (H : 8*(64*(M-1)) ≤ K) (H' : 300*M ≤ K)
    (hs : s.Nonempty) {X Y : ι → ℝ}
    (xp : ∀ i ∈ s, 0 ≤ X i) (yp : ∀ i ∈ s, 0 ≤ Y i)
    (xe : aeAvg s (fun i => Real.exp (X i / 8)) ≤ 41/16)
    (ye : aeAvg s (fun i => Real.exp (Y i / 8)) ≤ M)
    (hc : 1595/1000 < aeCov s X Y) {a : ℝ} (ha : 0 < a) (ua : a ≤ 1/8)
    (budget : K*a + 100*(64*(M-1))*a^2 ≤ 1595/1000) :
    0 < aeCov s (fun i => Real.exp (a * X i)) (fun i => Real.exp (a * Y i)) := by
  let U := fun i => asSlope a (X i)
  let V := fun i => asSlope a (Y i)
  have hU : 0 ≤ aeAvg s U ∧ aeAvg s U ≤ aeAvg s X + 64*a*((41/16:ℝ)+(-1)) + (-8*a)*aeAvg s X :=
    asSlopeMeans hs xp xe ha ua
  have hV : 0 ≤ aeAvg s V ∧ aeAvg s V ≤ aeAvg s Y + 64*a*(M+(-1)) + (-8*a)*aeAvg s Y :=
    asSlopeMeans hs yp ye ha ua
  have xy : aeAvg s (fun i => X i * Y i) ≤ aeAvg s (fun i => U i * V i) :=
    aeMono fun i hi => mul_le_mul (asSlopeLo ha _) (asSlopeLo ha _)
      (yp i hi) ((xp i hi).trans (asSlopeLo ha _))
  have prod := mul_le_mul hU.2 hV.2 hV.1 (hU.1.trans hU.2)
  have x0 : 0 ≤ aeAvg s X := div_nonneg (sum_nonneg xp) (by positivity)
  have y0 : 0 ≤ aeAvg s Y := div_nonneg (sum_nonneg yp) (by positivity)
  have my := asFirst ye
  have loss := asLoss ha x0 y0 (by linarith only [asFirst xe]) my H H' (by linarith only [my,hM]) budget
  have pos : 0 < aeCov s U V := by
    unfold aeCov at hc ⊢
    linarith only [prod.trans loss,xy,hc]
  have shift (W : ι → ℝ) :
      (fun i => Real.exp (a*W i)) = (fun i => 1 + a*asSlope a (W i)) := by
    funext i
    rw [asSlope,mul_div_cancel₀ _ ha.ne']
    ring
  rw [shift X,shift Y,asTransform hs]
  exact mul_pos (pow_pos ha 2) pos

#print axioms asExpBudget
end Pairing.Work.Growth
