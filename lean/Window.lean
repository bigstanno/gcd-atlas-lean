import Interpolate
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
open Filter
open scoped Topology
noncomputable section
namespace Pairing
set_option maxHeartbeats 2000000
variable {L R X Y T u : ℝ}

def star : ℝ := (3+Real.sqrt 5)/2
def alpha (d p : ℝ) := star + d / Real.log p
def scale (a p : ℝ) := p^(1-a)
def ratio (a p q k : ℝ) := k*q*scale a p
def crossTerm (k d : ℝ) := k^star * Real.exp (-Real.sqrt 5*d)
def profile (D k d : ℝ) := D-crossTerm k d
def pivot (D k : ℝ) := Real.log (k^star / D)/Real.sqrt 5
lemma square : star^2-3*star+1=0 := by
  unfold star
  nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ)≤5)]
lemma starBounds : 2.5 < star ∧ star < 3 := by
  unfold star
  have a := Real.sq_sqrt (by norm_num : (0:ℝ)≤5)
  constructor <;> nlinarith [Real.sqrt_nonneg 5]
theorem enter {D k d : ℝ} (hd : 0<D) (hk : 0<k) :
    (profile D k d < 0 ↔ d < pivot D k) ∧
    (profile D k d = 0 ↔ d = pivot D k) ∧
    (0 < profile D k d ↔ pivot D k < d) := by
  have sp : 0<Real.sqrt 5 := by positivity
  have h : 0<k^star := by positivity
  have e : crossTerm k d = k^star/Real.exp (d*Real.sqrt 5) := by
    rw [crossTerm,neg_mul,mul_comm (Real.sqrt 5),Real.exp_neg,div_eq_mul_inv]
  rw [profile,pivot,e,sub_neg,sub_eq_zero,sub_pos,lt_div_iff₀ (Real.exp_pos _),
    eq_div_iff (Real.exp_pos _).ne',div_lt_iff₀ (Real.exp_pos _),lt_div_iff₀ sp,
    eq_div_iff sp.ne',div_lt_iff₀ sp,Real.lt_log_iff_exp_lt (div_pos h hd),
    Real.log_lt_iff_lt_exp (div_pos h hd),show (d*Real.sqrt 5=Real.log (k^star/D)) ↔ Real.exp (d*Real.sqrt 5)=k^star/D by
      constructor
      · intro eq; rw [eq,Real.exp_log (div_pos h hd)]
      intro eq; apply Real.exp_injective; rw [eq,Real.exp_log (div_pos h hd)],lt_div_iff₀ hd,eq_div_iff hd.ne',div_lt_iff₀ hd,mul_comm D]
  simp
lemma balance {p : ℝ} (hp : 1<p) (d : ℝ) :
    p^(alpha d p - 1 - alpha d p*(alpha d p - 2)) =
      Real.exp (-Real.sqrt 5*d - d^2/Real.log p) := by
  have h := Real.log_pos hp
  rw [Real.rpow_def_of_pos (by linarith : 0<p)]
  congr 1
  unfold alpha star
  field_simp
  nlinarith only [congrArg (fun v => v*(Real.log p)^2) (Real.sq_sqrt (by norm_num : (0:ℝ)≤5))]
lemma exactRate {p q k : ℝ} (hp : 1<p) (hq : 0<q) (hk : 0<k) (d : ℝ) :
    (p/q)^(alpha d p)/scale (alpha d p) p =
      (k/ratio (alpha d p) p q k)^(alpha d p) *
      Real.exp (-Real.sqrt 5*d-d^2/Real.log p) := by
  have pp : 0<p := by linarith
  rw [← balance hp]
  generalize alpha d p = a
  rw [ratio,scale,show k/(k*q*p^(1-a))=p^(a-1)/q by
    rw [show a-1= -(1-a) by ring,Real.rpow_neg pp.le];field_simp,
    Real.div_rpow pp.le hq.le,Real.div_rpow (Real.rpow_nonneg pp.le _) hq.le,← Real.rpow_mul pp.le]
  rw [div_mul_eq_mul_div,← Real.rpow_add pp,div_right_comm,← Real.rpow_sub pp]
  ring_nf
variable {ι : Type*} {f : Filter ι} {p q k : ι → ℝ} {K d : ℝ}
lemma moving (hp : Tendsto p f atTop) (d : ℝ) :
    Tendsto (fun i => alpha d (p i)) f (𝓝 star) := by
  simpa only [alpha,add_zero,Function.comp_apply] using ((Real.tendsto_log_atTop.comp hp).const_div_atTop d).const_add star
theorem rate (hp : Tendsto p f atTop) (hq : ∀ᶠ i in f, 0<q i)
    (hk : Tendsto k f (𝓝 K)) (kp : 0<K)
    (hr : Tendsto (fun i => ratio (alpha d (p i)) (p i) (q i) (k i)) f (𝓝 1)) :
    Tendsto (fun i => (p i/q i)^(alpha d (p i))/scale (alpha d (p i)) (p i))
      f (𝓝 (crossTerm K d)) := by
  have kl := hk.div hr one_ne_zero
  rw [div_one] at kl
  have e := (((Real.tendsto_log_atTop.comp hp).const_div_atTop (d^2)).const_sub (-Real.sqrt 5*d)).rexp
  rw [sub_zero] at e
  apply ((kl.rpow (moving hp d) (Or.inl kp.ne')).mul e).congr'
  filter_upwards [hp.eventually (eventually_gt_atTop 1),hq,hk.eventually (lt_mem_nhds kp)] with i a b c
  exact (exactRate a b c d).symm
#print axioms rate
end Pairing
