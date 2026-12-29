import ATLLower
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Complex.ExponentialBounds

noncomputable section
namespace Pairing.Work.Growth
open Finset

private def avlSlope (a x : ℝ) : ℝ := (Real.exp (a*x)-1)/a

private theorem avlSlopeLo {a : ℝ} (ha : 0 < a) (x : ℝ) : x ≤ avlSlope a x := by
  rw [avlSlope, le_div_iff₀ ha]
  linarith [Real.add_one_le_exp (a*x)]

/-- A uniform majorant for the normalized exponential remainder.
Convexity bounds its derivative by a multiple of the larger exponential. -/
private theorem avlSlopeHi {a x : ℝ} (ha : 0 < a) (ua : a ≤ 1/8) (hx : 0 ≤ x) :
    avlSlope a x ≤ x + (64*a)*(Real.exp (x/8) + (-1)) + (-8*a)*x := by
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
  rw [avlSlope, div_le_iff₀ ha]
  linarith only [b]

variable {ι : Type} {s : Finset ι}

/-- Affine changes of both variables contribute the product of the two slopes. -/
private theorem avlTransform (hs : s.Nonempty) (U V : ι → ℝ) (a : ℝ) :
    aeCov s (fun i => 1 + a * U i) (fun i => 1 + a * V i) = a^2 * aeCov s U V := by
  have eq : (fun i => (1 + a*U i)*(1+a*V i)) =
      fun i => 1 + a * U i + a * V i + a^2 * (U i*V i) := by
    funext i
    ring
  unfold aeCov
  rw [eq]
  simp only [aeAdd, aeScale, aeConst hs]
  ring

private theorem avlFirst {M : ℝ} {X : ι → ℝ} (hs : s.Nonempty)
    (xe : aeAvg s (fun i => Real.exp (X i / 8)) ≤ M) : aeAvg s X ≤ (800/164)*M + (-4) := by
  have h1 : (164:ℝ)/100 ≤ Real.exp (1/2) := by
    have hi := Real.exp_one_gt_d9
    rw [show (1:ℝ)=1/2+1/2 by norm_num, Real.exp_add] at hi
    by_contra! h
    nlinarith only [hi,pow_le_pow_left₀ (Real.exp_pos _).le h.le 2]
  refine le_trans (aeMono (f:=X) (g:=fun i => (800/164)*Real.exp (X i/8)+(-4)) ?_) ?_
  · intro i _
    have h := Real.add_one_le_exp (X i/8-1/2)
    rw [Real.exp_sub] at h
    linarith only [h, div_le_div_of_nonneg_left (Real.exp_pos (X i/8)).le (by norm_num) h1]
  · rw [aeAdd,aeScale,aeConst hs]
    linarith only [xe]
private theorem avlSlopeMeans (hs : s.Nonempty) {X : ι → ℝ} {M : ℝ}
    (xp : ∀ i ∈ s, 0 ≤ X i) (xe : aeAvg s (fun i => Real.exp (X i / 8)) ≤ M)
    {a : ℝ} (ha : 0 < a) (ua : a ≤ 1/8) :
    0 ≤ aeAvg s (fun i => avlSlope a (X i)) ∧
    aeAvg s (fun i => avlSlope a (X i)) ≤ aeAvg s X + 64*a*(M+(-1)) + (-8*a)*aeAvg s X := by
  constructor
  · rw [← aeConst hs 0]
    exact aeMono fun i hi => (xp i hi).trans (avlSlopeLo ha _)
  · refine le_trans (aeMono (f := fun i => avlSlope a (X i))
      (g := fun i => X i + 64*a*(Real.exp (X i/8)+(-1)) + (-8*a)*X i) fun i hi =>
      avlSlopeHi ha ua (xp i hi)) ?_
    simp only [aeAdd,aeScale,aeConst hs]
    linarith only [mul_le_mul_of_nonneg_left xe ha.le]

private theorem avlLoss {a x y : ℝ} (ha : 0 < a) (ua : a ≤ 1/128)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (mx : x ≤ (800/164)*(17/10)+(-4))
    (my : y ≤ (800/164)*(52/25)+(-4)) :
    (x + 64*a*((17/10:ℝ)+(-1)) + (-8*a)*x) * (y + 64*a*(52/25+(-1)) + (-8*a)*y) ≤
      x*y + 12/5 := by
  have lin : (224/5)*y + (1728/25)*x - 16*x*y ≤ 297 := by
    rcases le_total 0 (1728/25-16*y) with h|h
    · linarith only [mul_nonneg (sub_nonneg.mpr mx) h,hy]
    · linarith only [mul_nonpos_of_nonneg_of_nonpos hx h,my]
  linarith only [mul_le_mul_of_nonneg_left lin
    (show 0 ≤ a*(1-8*a) from mul_nonneg ha.le (by linarith)),ua,
    pow_le_pow_left₀ ha.le ua 2, mul_nonneg (sq_nonneg a) (mul_nonneg hx hy)]

theorem avlExp (hs : s.Nonempty) {X Y : ι → ℝ}
    (xp : ∀ i ∈ s, 0 ≤ X i) (yp : ∀ i ∈ s, 0 ≤ Y i)
    (xe : aeAvg s (fun i => Real.exp (X i / 8)) ≤ 17/10)
    (ye : aeAvg s (fun i => Real.exp (Y i / 8)) ≤ 52/25)
    (hc : 12/5 < aeCov s X Y) {a : ℝ} (ha : 0 < a) (ua : a ≤ 1/128) :
    0 < aeCov s (fun i => Real.exp (a * X i)) (fun i => Real.exp (a * Y i)) := by
  let U := fun i => avlSlope a (X i)
  let V := fun i => avlSlope a (Y i)
  have hU : 0 ≤ aeAvg s U ∧ aeAvg s U ≤ aeAvg s X + 64*a*((17/10:ℝ)+(-1)) + (-8*a)*aeAvg s X :=
    avlSlopeMeans hs xp xe ha (by linarith)
  have hV : 0 ≤ aeAvg s V ∧ aeAvg s V ≤ aeAvg s Y + 64*a*(52/25+(-1)) + (-8*a)*aeAvg s Y :=
    avlSlopeMeans hs yp ye ha (by linarith)
  have xy : aeAvg s (fun i => X i * Y i) ≤ aeAvg s (fun i => U i * V i) :=
    aeMono fun i hi => mul_le_mul (avlSlopeLo ha _) (avlSlopeLo ha _)
      (yp i hi) ((xp i hi).trans (avlSlopeLo ha _))
  have prod := mul_le_mul hU.2 hV.2 hV.1 (hU.1.trans hU.2)
  have x0 : 0 ≤ aeAvg s X := div_nonneg (sum_nonneg xp) (by positivity)
  have y0 : 0 ≤ aeAvg s Y := div_nonneg (sum_nonneg yp) (by positivity)
  have loss := avlLoss ha ua x0 y0 (avlFirst hs xe) (avlFirst hs ye)
  have pos : 0 < aeCov s U V := by
    unfold aeCov at hc ⊢
    linarith only [prod.trans loss,xy,hc]
  have shift (W : ι → ℝ) :
      (fun i => Real.exp (a*W i)) = (fun i => 1 + a*avlSlope a (W i)) := by
    funext i
    rw [avlSlope,mul_div_cancel₀ _ ha.ne']
    ring
  rw [shift X,shift Y,avlTransform hs]
  exact mul_pos (pow_pos ha 2) pos

#print axioms avlExp
end Pairing.Work.Growth


