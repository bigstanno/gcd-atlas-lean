import ParityTail
import OffPeak
open Filter
open scoped Topology
noncomputable section
namespace Pairing.Coef
set_option maxHeartbeats 2600000
variable {d M : ℝ} {p q : ℕ}
open Board
structure FourBounds (d M : ℝ) (p q : ℕ) : Prop where
  residual : let a := exponent d p
             |remain p q a (S a)-S a*t d p q| ≤ budget d M p*S a/4
  cutoff : let a := exponent d p
           0 ≤ K a*E a*S a-Y p 1 a ∧ K a*E a*S a-Y p 1 a ≤ budget d M p*(K a*E a*S a)
  extra : let a := exponent d p
          0 ≤ Y p q a-Y p 1 a ∧ Y p q a-Y p 1 a ≤ budget d M p*(K a*E a*S a)
  degree : let a := exponent d p
           0 ≤ (m p q:ℝ)*(E a-F p q a) ∧
             (m p q:ℝ)*(E a-F p q a) ≤ budget d M p*E a*(m p q:ℝ)

lemma finish (hp : 1≤p) (hq : p≤q) (ha : 2≤exponent d p) (hu : exponent d p≤3)
    (big : 32≤M) (bigS : 18*S (exponent d p)≤M) (sm : budget d M p≤4)
    (b : FourBounds d M p q) : estimates d M p q := by
  let a := exponent d p
  have p0 : (0:ℝ)<p := by positivity
  have pp : 0<(p:ℝ)^a := by positivity
  have s : 1≤S a := S1 (by linarith : 1<exponent d p)
  have sp : 0<S a := by linarith
  have mp : 0<M := by linarith
  have e : u d p = p/(p:ℝ)^a := by
    change (p:ℝ)^(1-a) = _
    rw [Real.rpow_sub p0,Real.rpow_one]
  have bu : M ≤ budget d M p * (p:ℝ)^a := by
    unfold budget
    rw [e,mul_assoc _ ((p:ℝ)/_) _,div_mul_cancel₀ _ pp.ne']
    calc
      M = M*(1/(p:ℝ))*p := by field_simp
      _ ≤ _ := by gcongr; exact le_add_of_nonneg_left (by positivity)
  have bs := mul_le_mul_of_nonneg_right bu sp.le
  have ub : 8/(p:ℝ)^a ≤ budget d M p*S a/4 := by
    rw [div_le_iff₀ pp]
    linarith only [bs,mul_le_mul_of_nonneg_right big sp.le,s]
  have h := parity ha hu hp
  refine ⟨h.1,h.2.trans ub,(div_le_div_of_nonneg_right (by norm_num : (1:ℝ)≤8) pp.le).trans ub,
    b.residual,?_,b.cutoff,b.extra,b.degree⟩
  have o := Board.offPeakBound hp (hp.trans hq) a
  have t1 : t d p q ≤ 1 := by
    apply Real.rpow_le_one (by positivity) ((div_le_one (by exact_mod_cast (hp.trans hq) : (0:ℝ)<q)).mpr (by exact_mod_cast hq))
    exact le_trans (by norm_num) ha
  have ds : 0≤D a := by
    have ap : 0<a-1 := by change 2≤a at ha;linarith
    unfold D;positivity
  have z0 : 0≤trunc p a (S a) := by
    have w : 0 ≤ S a * D a * scale a p := mul_nonneg (mul_nonneg sp.le ds) (Real.rpow_nonneg p0.le _)
    exact w.trans (sub_nonneg.mp h.1)
  have w := (abs_le.mp b.residual).2
  change remain p q a (S a)-S a*t d p q ≤ _ at w
  unfold remain at w
  have v : mass p q a ≤ 3*S a := by
    linarith only [w,z0,mul_le_mul_of_nonneg_right sm sp.le,mul_le_mul_of_nonneg_left t1 sp.le,
      (by positivity : 0≤1/(p:ℝ)^a)]
  refine ⟨o.1,o.2.1.trans ((pow_le_pow_left₀ o.2.2 v 2).trans ?_)⟩
  change 18*S a≤M at bigS
  linarith only [bs,mul_le_mul_of_nonneg_right bigS sp.le]
#print axioms finish

variable {ι : Type*} {l : Filter ι} {P Q R : ι → ℕ}
theorem paired (hp : Tendsto (fun i => (P i:ℝ)) l atTop)
    (adj : ∀ᶠ i in l, Adjacent (target d (P i)) (Q i) (R i))
    (big : 32 ≤ M) (large : 18*S star < M)
    (left : ∀ᶠ i in l, FourBounds d M (P i) (Q i))
    (right : ∀ᶠ i in l, FourBounds d M (P i) (R i)) :
    Tendsto (fun i => reading d (P i) (Q i) (R i)) l (𝓝 (profile (D star) (K star) d)) := by
  have ha : Tendsto (fun i => exponent d (P i)) l (𝓝 star) := moving hp d
  have sl : Tendsto (fun i => S (exponent d (P i))) l (𝓝 (S star)) := colN.lim ha
  have v := vanishes hp d
  have b := (((v.add (hp.const_div_atTop 1)).const_mul M).mul v)
  rw [mul_zero] at b
  have k := (limits ha).1
  have kp := pos.2.2.1
  obtain ⟨ql,rl,_⟩ := tracked hp k kp adj
  have both : ∀ᶠ i in l, estimates d M (P i) (Q i) ∧ estimates d M (P i) (R i) := by
    filter_upwards [hp.eventually (eventually_ge_atTop 1),
        ha.eventually (lt_mem_nhds (show 2<star by linarith [starBounds.1])),
        ha.eventually (gt_mem_nhds starBounds.2),(sl.const_mul 18).eventually (gt_mem_nhds large),
        b.eventually (gt_mem_nhds (show (0:ℝ)<4 by norm_num)),left,right,
        k.eventually (lt_mem_nhds kp),
        (negligible hp k d).eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1/2)),
        ql.eventually (lt_mem_nhds (by norm_num : (1:ℝ)/2<1)),
        rl.eventually (lt_mem_nhds (by norm_num : (1:ℝ)/2<1))]
        with i p1 lo hi hs hb q r' a t x y
    have pp : (1:ℝ)≤P i := p1
    have pp' : (0:ℝ)<P i := by linarith
    have m (n : ℕ) (h : coord d (K (exponent d (P i))) (P i) (P i)<coord d (K (exponent d (P i))) (P i) n) :
        P i≤n := by
      have up : 0<scale (alpha d (P i)) (P i) := Real.rpow_pos_of_pos pp' _
      unfold coord r ratio at h
      rw [mul_lt_mul_iff_left₀ up,mul_lt_mul_iff_right₀ (show 0<K (exponent d (P i)) from a)] at h
      exact_mod_cast h.le
    have g : 1≤P i := by exact_mod_cast pp
    exact ⟨finish g (m _ (t.trans x)) lo.le hi.le big hs.le hb.le q,
           finish g (m _ (t.trans y)) lo.le hi.le big hs.le hb.le r'⟩
  exact law hp adj (both.mono fun _ h => h.1) (both.mono fun _ h => h.2)
#print axioms paired
end Pairing.Coef
