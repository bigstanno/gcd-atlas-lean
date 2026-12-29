import Window
open Filter
open scoped Topology
noncomputable section
namespace Pairing
set_option maxHeartbeats 2000000
variable {L R X Y T : ℝ}
variable {ι : Type*} {f : Filter ι} {p k D q A x e z : ι → ℝ} {K B d M : ℝ}
def u (d p : ℝ) := scale (alpha d p) p
def r (d p q k : ℝ) := ratio (alpha d p) p q k
def t (d p q : ℝ) := (p/q)^(alpha d p)
def bound (d p M : ℝ) := M*(u d p + 1/p)
structure Side (d p q k D M x e z A : ℝ) : Prop where
  pos : 0<q
  triangle : |(x-1)/u d p| ≤ bound d p M
  mean : |(e-1)/u d p| ≤ bound d p M
  column : |(z-1)/u d p - (t d p q/u d p - D)| ≤ bound d p M
  response : A=(r d p q k - k/p*u d p)*x/(e*z)

lemma vanishes (hp : Tendsto p f atTop) (d : ℝ) :
    Tendsto (fun i => u d (p i)) f (𝓝 0) := by
  have l := (tendsto_rpow_atTop (show 0<star-1 by linarith [starBounds.1])).comp hp
  have v := l.inv_tendsto_atTop.mul_const (Real.exp (-d))
  rw [zero_mul] at v
  apply v.congr'
  filter_upwards [hp.eventually (eventually_gt_atTop 1)] with i b
  have pos : 0<p i := by linarith
  have log := Real.log_pos b
  change ((p i)^(star-1))⁻¹ * _ = _
  rw [u,scale,alpha,Real.rpow_def_of_pos pos,Real.rpow_def_of_pos pos,
    ← Real.exp_neg,← Real.exp_add]
  congr 1
  field_simp
  <;> ring

lemma squeeze {a : ι → ℝ} (hp : Tendsto p f atTop)
    (h : ∀ᶠ i in f, |a i|≤bound d (p i) M) : Tendsto a f (𝓝 0) := by
  have l := ((vanishes hp d).add (hp.const_div_atTop 1)).const_mul M
  rw [add_zero,mul_zero] at l
  have b := l.neg
  rw [neg_zero] at b
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' b l
  · exact h.mono fun i hi => (abs_le.mp hi).1
  exact h.mono fun i hi => (abs_le.mp hi).2

lemma restore {a : ι → ℝ} {c : ℝ} (hp : Tendsto p f atTop)
    (h : Tendsto (fun i => (a i-1)/u d (p i)) f (𝓝 c)) :
    Tendsto a f (𝓝 1) := by
  have l := (h.mul (vanishes hp d)).add_const 1
  rw [mul_zero,zero_add] at l
  apply l.congr'
  filter_upwards [hp.eventually (eventually_gt_atTop 0)] with i b
  have U : 0<u d (p i) := by unfold u scale;positivity
  rw [div_mul_cancel₀ _ U.ne',sub_add_cancel]

theorem single (hp : Tendsto p f atTop) (hk : Tendsto k f (𝓝 K)) (kp : 0<K)
    (hb : Tendsto D f (𝓝 B))
    (hr : Tendsto (fun i => r d (p i) (q i) (k i)) f (𝓝 1))
    (side : ∀ᶠ i in f, Side d (p i) (q i) (k i) (D i) M (x i) (e i) (z i) (A i)) :
    Tendsto (fun i => (A i-r d (p i) (q i) (k i))/u d (p i)) f (𝓝 (profile B K d)) := by
  have hx := squeeze (a:=fun i => (x i-1)/u d (p i)) hp (side.mono fun _ h => h.triangle)
  have he := squeeze (a:=fun i => (e i-1)/u d (p i)) hp (side.mono fun _ h => h.mean)
  have err := squeeze (a:=fun i => (z i-1)/u d (p i)-(t d (p i) (q i)/u d (p i)-D i))
    hp (side.mono fun _ h => h.column)
  have ht : Tendsto (fun i => t d (p i) (q i)/u d (p i)) f (𝓝 (crossTerm K d)) :=
    rate hp (side.mono fun _ h => h.pos) hk kp hr
  have hz := err.add (ht.sub hb)
  simp only [sub_add_cancel,zero_add] at hz
  have small : Tendsto (fun i => k i/p i*u d (p i)/u d (p i)) f (𝓝 0) := by
    apply (hk.div_atTop hp).congr'
    filter_upwards [hp.eventually (eventually_gt_atTop 0)] with i b
    have U : 0<u d (p i) := by unfold u scale;positivity
    exact (mul_div_cancel_right₀ _ U.ne').symm
  rw [profile,← neg_sub]
  exact Shift.residual (restore hp hx) (restore hp he) (restore hp hz) hr hx he hz small
    (side.mono fun _ h => h.response)
#print axioms single
end Pairing
