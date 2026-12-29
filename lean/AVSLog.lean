import AVSGap
noncomputable section
namespace Pairing.Work.Growth
open Finset Board Filter
open scoped Topology
set_option maxHeartbeats 3000000
variable {m n p q : ℕ} {a : ℝ}

theorem avsLogLower {x : ℝ} (h : 0 < x) : 1 - 1/x ≤ Real.log x := by
  have t := Real.log_le_sub_one_of_pos (inv_pos.mpr h)
  rw [Real.log_inv] at t
  rw [one_div]
  linarith

theorem avsLogBase {x : ℝ} (h : 3 ≤ x) : 1/2 ≤ Real.log x := by
  have hx : 0 < x := by linarith
  have t := avsLogLower hx
  have b : 1/x ≤ 1/2 := by rw [div_le_div_iff₀ hx (by norm_num)]; linarith
  linarith

private theorem logQuad {x : ℝ} (h : 1 ≤ x) :
    x - 1 - (x - 1)^2 ≤ Real.log x := by
  have hx : 0 < x := by linarith
  refine le_trans ?_ (avsLogLower hx)
  rw [le_sub_comm, div_le_iff₀ hx]
  linarith only [pow_nonneg (show 0 ≤ x-1 by linarith) 3]

private theorem logSmall {x : ℝ} (h : 1/2 ≤ x) (c : x ≤ 1) : 2*(x-1) ≤ Real.log x := by
  have hx : 0 < x := by linarith
  refine le_trans ?_ (avsLogLower hx)
  rw [le_sub_comm,div_le_iff₀ hx]
  nlinarith

/-- Elementary error calculation for the normalized balance. -/
theorem avsLogEstimate {P t w X U V F : ℝ}
    (p3 : 3 ≤ P) (tp : 0 < t) (wp : 0 < w) (wt : w ≤ t)
    (small : 576*P^2*t < 1)
    (x : 1 ≤ X) (x' : X ≤ 1 + 288*P^2*(t*t))
    (u : 1 ≤ U) (u' : |U - (1 + 2/3*t + 1/2*w)| ≤ 46*(t*t))
    (v : 1 + 2*w ≤ V) (v' : V ≤ 1 + 2*w + 576*P*(t*t))
    (f : 1/2 ≤ F) (f' : F ≤ 1) (f'' : 1-F ≤ 4*(t*t)) :
    let d := -Real.log (X / (U * V) * F)
    d ≤ 6*t ∧ |d - (2/3*t + 5/2*w)| ≤ (288*P^2 + 60)*(t*t) := by
  intro d
  have tt : 0 ≤ t*t := by positivity
  have pp : 0 < P := by linarith
  have xp : 0 < X := by linarith
  have up : 0 < U := by linarith
  have vp : 0 < V := by linarith
  have fp : 0 < F := by linarith
  have vl : 1 ≤ V := by linarith
  have logeq : d = Real.log U + Real.log V - Real.log X - Real.log F := by
    unfold d
    rw [Real.log_mul (by positivity) fp.ne',Real.log_div xp.ne' (by positivity),
      Real.log_mul up.ne' vp.ne']
    ring
  have s : 576*P*t ≤ 1 :=
    le_trans (mul_le_mul_of_nonneg_right (by nlinarith : 576*P ≤ 576*P^2) tp.le) small.le
  have t0 : 576*t ≤ 1 := by nlinarith only [s,p3,tp]
  have ts : 576*(t*t) ≤ t := by linarith only [mul_le_mul_of_nonneg_right t0 tp.le]
  obtain ⟨ulo,uhi⟩ := abs_le.mp u'
  have us : U - 1 ≤ 2*t := by linarith only [uhi,wt,ts,tp]
  have vs : V - 1 ≤ 3*t := by
    linarith only [v',wt,mul_le_mul_of_nonneg_right s tp.le]
  have uu := logQuad u
  have vv := logQuad vl
  have q1 : (U-1)^2 ≤ 4*(t*t) := by nlinarith only [us,u,tp]
  have q2 : (V-1)^2 ≤ 9*(t*t) := by nlinarith only [vs,vl,tp]
  have hiU := Real.log_le_sub_one_of_pos up
  have hiV := Real.log_le_sub_one_of_pos vp
  have hiX := Real.log_le_sub_one_of_pos xp
  have hiF := Real.log_le_sub_one_of_pos fp
  have loX := Real.log_nonneg x
  have loF := logSmall f f'
  have big : 576*P*(t*t) ≤ 288*P^2*(t*t) :=
    mul_le_mul_of_nonneg_right (by nlinarith) tt
  rw [logeq]
  refine ⟨?_,abs_le.mpr ⟨?_,?_⟩⟩
  · linarith only [us,vs,hiU,hiV,loX,loF,f'',ts,tt]
  · linarith only [uu,vv,hiX,hiF,x',ulo,v,f',q1,q2,tt]
  · linarith only [hiU,hiV,loX,loF,uhi,v',f'',big,tt]

#print axioms avsLogLower
#print axioms avsLogBase
#print axioms avsLogEstimate
end Pairing.Work.Growth
