import PairLaw
open Filter
open scoped Topology
noncomputable section
namespace Pairing
set_option maxHeartbeats 2000000
variable {L R X Y T : ℝ}

variable {p k d D M x e z A q : ℝ}
def prediction (d p q D : ℝ) := D-t d p q/u d p
lemma endpoint (s : Side d p q k D M x e z A)
    (hp : 0<p) (he : 0<e) (hz : 0<z) :
    (A-r d p q k)/u d p - prediction d p q D =
      (r d p q k * (((x-1)/u d p) - ((e-1)/u d p)*z -
       ((z-1)/u d p - (t d p q/u d p-D))) - k/p*x +
       (r d p q k - e*z)*prediction d p q D)/(e*z) := by
  have pos : 0<u d p := by unfold u scale;positivity
  rw [s.response,prediction]
  field_simp
  ring

lemma control (s : Side d p q k D M x e z A)
    (hp : 0<p) (he : 0<e) (hz : 0<z) :
    |(A-r d p q k)/u d p - prediction d p q D| ≤
     (|r d p q k| * ((2+z)*bound d p M) + |k/p*x| +
       |r d p q k - e*z| * |prediction d p q D|)/(e*z) := by
  rw [endpoint s hp he hz,abs_div,abs_of_pos (mul_pos he hz)]
  apply div_le_div_of_nonneg_right _ (mul_pos he hz).le
  apply (abs_add_le _ _).trans
  rw [abs_mul (r d p q k-e*z)]
  refine add_le_add ?_ le_rfl
  apply (abs_sub _ _).trans
  refine add_le_add ?_ le_rfl
  rw [abs_mul]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  apply (abs_sub _ _).trans
  apply (add_le_add ((abs_sub _ _).trans (add_le_add s.triangle
    (show |(e-1)/u d p*z| ≤ bound d p M*z by
      rw [abs_mul,abs_of_pos hz];exact mul_le_mul_of_nonneg_right s.mean hz.le))) s.column).trans
  exact le_of_eq (by ring)

def pairedT (l h d p k : ℝ) := mix (r d p l k) (r d p h k) (t d p l) (t d p h)
def corrected (l h d p k D : ℝ) := D-pairedT l h d p k/u d p
theorem calibrated {l h X Y ε : ℝ}
    (sep : r d p l k<r d p h k) (lo : r d p l k≤1) (hi : 1≤r d p h k)
    (ax : |(X-r d p l k)/u d p - prediction d p l D|≤ε)
    (ay : |(Y-r d p h k)/u d p - prediction d p h D|≤ε) :
    |readout d p k l h X Y-corrected l h d p k D|≤ε := by
  have eq : corrected l h d p k D =
      mix (r d p l k) (r d p h k) (prediction d p l D) (prediction d p h D) := by
    rw [corrected,pairedT,prediction,prediction,mix,mix]
    have ne := (sub_pos.mpr sep).ne'
    simp only [div_eq_mul_inv]
    field_simp
    ring
  rw [readout,cancel sep,eq]
  exact stable sep lo hi ax ay

theorem collapse {l h : ℝ} (dp : 0<D) (up : 0<u d p)
    (tp : 0<pairedT l h d p k) :
    corrected l h d p k D/D =
      1-Real.exp (-Real.log (D*u d p/pairedT l h d p k)) := by
  rw [corrected,Real.exp_neg,Real.exp_log (by positivity)]
  field_simp

#print axioms calibrated
#print axioms control
end Pairing
