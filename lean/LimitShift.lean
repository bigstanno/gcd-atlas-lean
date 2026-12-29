import Bound
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Topology.Instances.Real.Lemmas
open Filter
open scoped Topology
namespace Shift
noncomputable section
variable {ι : Type*} {f : Filter ι} {x z e r w b a : ι → ℝ} {L : ℝ}
theorem residual
    (ex : Tendsto x f (𝓝 1)) (ee : Tendsto e f (𝓝 1)) (ez : Tendsto z f (𝓝 1))
    (er : Tendsto r f (𝓝 1))
    (hx : Tendsto (fun i => (x i-1)/w i) f (𝓝 0))
    (he : Tendsto (fun i => (e i-1)/w i) f (𝓝 0))
    (hz : Tendsto (fun i => (z i-1)/w i) f (𝓝 L))
    (hb : Tendsto (fun i => b i/w i) f (𝓝 0))
    (eq : ∀ᶠ i in f, a i = (r i-b i)*x i/(e i*z i)) :
    Tendsto (fun i => (a i-r i)/w i) f (𝓝 (-L)) := by
  have top := ((er.mul ((hx.sub (he.mul ez)).sub hz)).sub (hb.mul ex))
  have d := top.div (ee.mul ez) (by norm_num)
  simp only [zero_mul,sub_zero,zero_sub,one_mul,div_one] at d
  apply d.congr'
  filter_upwards [eq,ee.eventually (lt_mem_nhds zero_lt_one),ez.eventually (lt_mem_nhds zero_lt_one)] with i hi en zn
  rw [hi]
  simp only [Pi.div_apply,div_eq_mul_inv,mul_inv_rev,Pi.mul_apply,Pi.inv_apply]
  field_simp
  <;> ring

theorem negativeSide (pos : 0<L)
    (hw : ∀ᶠ i in f, 0<w i)
    (res : Tendsto (fun i => (a i-r i)/w i) f (𝓝 (-L)))
    (rnd : Tendsto (fun i => (r i-1)/w i) f (𝓝 0)) :
    Tendsto (fun i => (a i-1)/w i) f (𝓝 (-L)) ∧ ∀ᶠ i in f, a i<1 := by
  have t := res.add rnd
  simp only [add_zero,← add_div,sub_add_sub_cancel] at t
  refine ⟨t,?_⟩
  filter_upwards [hw,t.eventually (gt_mem_nhds (neg_lt_zero.mpr pos))] with i h u
  have v := (div_lt_iff₀ h).mp u
  linarith
theorem exponents {a : ℝ} (l : 2<a) (u : a≤9/4) :
    0<a*(a-2) ∧ a*(a-2)<(a-1)*(1-0.525) ∧ a*(a-2)<a-1 := by
  have h := mul_nonneg (sub_nonneg.mpr l.le) (sub_nonneg.mpr u)
  exact ⟨by nlinarith,by nlinarith,by nlinarith⟩
#print axioms residual
#print axioms negativeSide
#print axioms exponents
end
end Shift
