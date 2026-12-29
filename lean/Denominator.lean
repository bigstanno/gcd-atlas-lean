import Mix
open Set
noncomputable section
namespace Atlas
lemma mixMass : Mix false mass := by
  refine ⟨P,fun p => if p.val.2 < p.val.1 then 2 * Real.exp (-Real.log ((p.val.1:ℝ)+1)) else 0,
    fun p => -Real.log ((p.val.2:ℝ)+1)-Real.log ((p.val.1:ℝ)+1),
    fun p => by dsimp; split <;> positivity, by simp,?_⟩
  intro s hs
  apply (massSeries hs).congr_fun
  intro p
  simp only [tri,powN]
  split
  · rw [Real.rpow_def_of_pos (by positivity : (0:ℝ)<p.val.1+1),
        Real.rpow_def_of_pos (by positivity : (0:ℝ)<p.val.2+1),mul_assoc,
        ← Real.exp_add,← Real.exp_add]
    congr 2; ring
  · ring

lemma mixW : Mix false (fun s => (2:ℝ)^s + 2^(-s)) := by
  apply ((atom false 1 (Real.log 2) (by norm_num) (by simp)).add
    (atom false 1 (-Real.log 2) (by norm_num) (by simp))).congr
  intro s _
  simp [Real.rpow_def_of_pos (by norm_num : (0:ℝ)<2)]

lemma convexY : ConvexOn ℝ strip (fun s => Real.log (denominator s)) := by
  have p (s : ℝ) (hs : s ∈ strip) : 0 < mass s * ((2:ℝ)^s+2^(-s)) :=
    mul_pos (mass_estimate hs).1 (by positivity)
  have c := (mixMass.mul mixW).convex p
  have h : ConcaveOn ℝ strip (fun s => Real.log (1-s)) := by
    refine ⟨convex_Ioo _ _,?_⟩
    intro x hx y hy a b ha hb hab
    have j := strictConcaveOn_log_Ioi.concaveOn.2 (sub_pos.mpr hx.2 : 1-x ∈ Ioi (0:ℝ))
      (sub_pos.mpr hy.2 : 1-y ∈ Ioi (0:ℝ)) ha hb hab
    simp only [smul_eq_mul] at j ⊢
    rwa [show 1-(a*x+b*y)=a*(1-x)+b*(1-y) by nlinarith]
  apply (c.sub h).congr
  intro s hs
  simp only [Pi.sub_apply,denominator,Real.log_div (p s hs).ne' (sub_pos.mpr hs.2).ne']
#print axioms convexY
end Atlas
