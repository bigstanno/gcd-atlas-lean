import Crossover
open Filter
open scoped Topology
noncomputable section
namespace Pairing
set_option maxHeartbeats 2000000
variable {L R X Y T : ℝ}

variable {ι : Type*} {f : Filter ι} {p k D q₁ q₂ A₁ A₂ x₁ x₂ e z₁ z₂ e₁ e₂ : ι → ℝ} {K B d M : ℝ}
def readout (d p k q₁ q₂ A₁ A₂ : ℝ) :=
  (mix (r d p q₁ k) (r d p q₂ k) A₁ A₂-1)/u d p

lemma directly (p k d q₁ q₂ A₁ A₂ : ℝ) (c : 0<k) (b : 0<p) (lt : q₁<q₂) :
    mix (r d p q₁ k) (r d p q₂ k) A₁ A₂ =
    ((q₂-1/(k*u d p))*A₁ + (1/(k*u d p)-q₁)*A₂)/(q₂-q₁) := by
  have up : 0<u d p := by unfold u scale; positivity
  have dp : 0<q₂-q₁ := sub_pos.mpr lt
  change mix (k*q₁*u d p) (k*q₂*u d p) A₁ A₂ = _
  rw [mix,show k*q₂*u d p-k*q₁*u d p = k*u d p*(q₂-q₁) by ring]
  field_simp

theorem pairLaw (hp : Tendsto p f atTop) (hk : Tendsto k f (𝓝 K)) (kp : 0<K)
    (hb : Tendsto D f (𝓝 B))
    (hl : Tendsto (fun i => r d (p i) (q₁ i) (k i)) f (𝓝 1))
    (hr : Tendsto (fun i => r d (p i) (q₂ i) (k i)) f (𝓝 1))
    (sep : ∀ᶠ i in f, r d (p i) (q₁ i) (k i)<r d (p i) (q₂ i) (k i) ∧
      r d (p i) (q₁ i) (k i)≤1 ∧ 1≤r d (p i) (q₂ i) (k i))
    (left : ∀ᶠ i in f, Side d (p i) (q₁ i) (k i) (D i) M (x₁ i) (e₁ i) (z₁ i) (A₁ i))
    (right : ∀ᶠ i in f, Side d (p i) (q₂ i) (k i) (D i) M (x₂ i) (e₂ i) (z₂ i) (A₂ i)) :
    Tendsto (fun i => readout d (p i) (k i) (q₁ i) (q₂ i) (A₁ i) (A₂ i))
      f (𝓝 (profile B K d)) :=
  pairedLimit sep (single hp hk kp hb hl left) (single hp hk kp hb hr right)

theorem identify {a b : ℝ} (h : a<b) (kp : 0<K) :
    (Real.exp (-Real.sqrt 5*a)*profile B K b - Real.exp (-Real.sqrt 5*b)*profile B K a) /
      (Real.exp (-Real.sqrt 5*a)-Real.exp (-Real.sqrt 5*b)) = B ∧
    (profile B K b-profile B K a)/(Real.exp (-Real.sqrt 5*a)-Real.exp (-Real.sqrt 5*b))=K^star ∧
    profile B K a < profile B K b := by
  have v : Real.exp (-Real.sqrt 5*b)<Real.exp (-Real.sqrt 5*a) :=
    Real.exp_lt_exp.mpr (mul_lt_mul_of_neg_left h (neg_lt_zero.mpr (by positivity)))
  have c : 0<K^star := by positivity
  unfold profile crossTerm
  refine ⟨?_,?_,by nlinarith⟩ <;> rw [div_eq_iff (sub_pos.mpr v).ne'] <;> ring
#print axioms pairLaw
#print axioms identify
end Pairing
