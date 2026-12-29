import Bounds
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
open Set Filter
open scoped Topology
noncomputable section
namespace Atlas
structure Family where
  size : ℕ → ℕ
  coeff : ℕ → ℕ → ℝ
  rate : ℕ → ℕ → ℝ
  nn : ∀ n i, 0 ≤ coeff n i

def Family.value (f : Family) (n : ℕ) (x : ℝ) :=
  ∑ i ∈ Finset.range (f.size n), f.coeff n i * Real.exp (f.rate n i * x)

def Family.converges (f : Family) (g : ℝ → ℝ) :=
  ∀ x ∈ strip, Tendsto (fun n => f.value n x) atTop (𝓝 (g x))

lemma Family.decreasing {f : Family} {g : ℝ → ℝ} (h : f.converges g)
    (neg : ∀ n i, f.rate n i ≤ 0) : AntitoneOn g strip := by
  intro x hx y hy hxy
  apply le_of_tendsto_of_tendsto (h y hy) (h x hx)
  filter_upwards with n
  apply Finset.sum_le_sum
  intro i _
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
    (mul_le_mul_of_nonpos_left hxy (neg n i))) (f.nn n i)

lemma Family.convex {f : Family} {g : ℝ → ℝ} (h : f.converges g)
    (pos : ∀ x ∈ strip, 0 < g x) :
    ConvexOn ℝ strip (fun x => Real.log (g x)) := by
  have cv : Convex ℝ strip := convex_Ioo _ _
  refine ⟨cv, ?_⟩
  intro x hx y hy a b ha hb hab
  have hm := cv hx hy ha hb hab
  simp only [smul_eq_mul] at hm ⊢
  let m := a*x+b*y
  let u := Real.log (g x)
  let v := Real.log (g y)
  let w := a*u+b*v
  have jensen (n : ℕ) : f.value n m / Real.exp w ≤
      a * (f.value n x / Real.exp u) + b * (f.value n y / Real.exp v) := by
    unfold Family.value
    rw [Finset.sum_div,Finset.sum_div,Finset.sum_div,Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro i _
    have c := convexOn_exp.2 (mem_univ (f.rate n i*x-u)) (mem_univ (f.rate n i*y-v)) ha hb hab
    simp only [smul_eq_mul] at c
    rw [show a*(f.rate n i*x-u)+b*(f.rate n i*y-v)=f.rate n i*m-w by unfold m w; ring] at c
    simp only [mul_div_assoc,← Real.exp_sub]
    exact (mul_le_mul_of_nonneg_left c (f.nn n i)).trans (by apply le_of_eq; ring)
  have lim := le_of_tendsto_of_tendsto
    ((h m hm).div_const (Real.exp w))
    ((((h x hx).div_const (Real.exp u)).const_mul a).add
      (((h y hy).div_const (Real.exp v)).const_mul b))
    (Eventually.of_forall jensen)
  rw [show Real.exp u = g x from Real.exp_log (pos x hx),
      show Real.exp v = g y from Real.exp_log (pos y hy),
      div_self (pos x hx).ne', div_self (pos y hy).ne',mul_one,mul_one,hab] at lim
  exact (Real.log_le_iff_le_exp (pos m hm)).2 ((div_le_one (Real.exp_pos w)).1 lim)

lemma bridge (mono : AntitoneOn numerator strip)
    (cy : ConvexOn ℝ strip (fun x => Real.log (denominator x)))
    (e : Enclosures numerator denominator) (b : denominator (9/16) ≤ 94)
    {x : ℝ} (hx : x ∈ strip) (small : x < 21/32) :
    denominator x < numerator x := by
  rcases le_or_gt x (9/16) with h|h
  · exact before hx h
  have num := mono hx (by norm_num [strip] : (22:ℝ)/32 ∈ strip)
    (by linarith)
  have upper : denominator x ≤ 94 := by
    apply le_of_not_gt
    intro gt
    have l := Real.log_lt_log (denom_estimate (by norm_num [strip] :
      (9:ℝ)/16 ∈ strip)).1 (lt_of_le_of_lt b gt)
    have r := Real.log_lt_log (denom_estimate (by norm_num [strip] :
      (21:ℝ)/32 ∈ strip)).1 (lt_of_le_of_lt e.e221 (lt_trans (by norm_num) gt))
    have sec := cy.slope_mono_adjacent (by norm_num [strip] : (9:ℝ)/16 ∈ strip)
      (by norm_num [strip] : (21:ℝ)/32 ∈ strip) h small
    exact (not_lt_of_ge sec) (lt_trans (div_neg_of_neg_of_pos (sub_neg.mpr r) (sub_pos.mpr small))
      (div_pos (sub_pos.mpr l) (sub_pos.mpr h)))
  exact lt_of_le_of_lt upper (lt_of_lt_of_le (by norm_num) (e.e213.trans num))
end Atlas
