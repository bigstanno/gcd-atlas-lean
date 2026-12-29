import Div03
open Atlas Arrival Filter Set
open scoped Topology
noncomputable section
namespace Study03
set_option maxHeartbeats 2400000

def lg (n : ℕ) := Real.log (size n)
lemma sizeTop : Tendsto size atTop atTop := tendsto_atTop_mono
  (fun n : ℕ => show (n:ℝ) ≤ size n by simp [size]) tendsto_natCast_atTop_atTop
lemma lgTop : Tendsto lg atTop atTop := Real.tendsto_log_atTop.comp sizeTop
lemma lgSmall : Tendsto (fun n => lg n / size n) atTop (𝓝 0) :=
  Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp sizeTop
lemma hLow (n : ℕ) : lg n ≤ harmonic 1 n := by
  induction n with
  | zero => simp [lg,size,harmonic]
  | succ n ih =>
    rw [Hstep]
    have a := sizePos n
    have b := sizePos (n+1)
    have h := Real.log_le_sub_one_of_pos (div_pos b a)
    rw [Real.log_div b.ne' a.ne',show size (n+1)/size n = 1+(size n)⁻¹ by
      unfold size;push_cast;field_simp] at h
    unfold lg at *
    linarith
lemma hHigh (n : ℕ) : harmonic 1 n ≤ 1+lg n := by
  have h := (Hmono (Nat.le_succ n)).trans (harmonicUpper (Nat.succ_pos n))
  simpa [lg,logB,size] using h
lemma hTiny : Tendsto (fun n => harmonic 1 n / size n) atTop (𝓝 0) := by
  have t := ((tendsto_const_nhds (x:=(1:ℝ))).div_atTop sizeTop).add lgSmall
  rw [zero_add] at t
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le lgSmall t
  · exact fun n => div_le_div_of_nonneg_right (hLow n) (sizePos n).le
  · intro n;dsimp only;rw [← add_div];exact div_le_div_of_nonneg_right (hHigh n) (sizePos n).le
lemma baseAsym : Tendsto (fun q => sumTo (base 1) q / lg q) atTop (𝓝 (5/2)) := by
  have h (q : ℕ) : sumTo (base 1) q = harmonic 1 (M q)+3/2*harmonic 1 q := by
    unfold base par
    rw [paritySum];norm_num [weight,Real.rpow_two,Real.rpow_neg]
  have u := (tendsto_const_nhds (x:=(5/2:ℝ))).add
    ((tendsto_const_nhds (x:=5/2+Real.log 2)).div_atTop lgTop)
  rw [add_zero] at u
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds u
  · filter_upwards [lgTop.eventually (eventually_gt_atTop 0)] with q hq
    rw [h,le_div_iff₀ hq]
    linarith [hLow q,Hmono (show q≤M q by unfold M;omega)]
  · filter_upwards [lgTop.eventually (eventually_gt_atTop 0)] with q hq
    rw [h,div_le_iff₀ hq,add_mul,div_mul_cancel₀ _ hq.ne']
    have a := hHigh (M q)
    rw [lg,mSize,Real.log_mul (by norm_num) (sizePos q).ne'] at a
    unfold lg
    linarith [show harmonic 1 q ≤ 1+Real.log (size q) from hHigh q]
end Study03
