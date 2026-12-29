import Bridge
import Mass
open Atlas Filter Set
open scoped Topology
noncomputable section
namespace Arrival
set_option maxHeartbeats 2000000 in
lemma closed {s : ℝ} (hs : s ∈ strip) :
    total s - diagVal s + 2*(1-0)*
      (zetaPos (2*s)+(weight s-1)*u2 s*zetaPos (2*s)-0) = numerator s := by
  have a := hs.1
  have z4 := zero_lt_one.trans_le (zeta_bounds (by linarith : 1 < 4*s)).1
  have u : 0 < u2 s := by unfold u2; positivity
  have um := sub_pos.mpr (uLess hs)
  have up : 0 < 1+u2 s := by positivity
  have w : weight s = 1/u2 s := by
    unfold weight u2
    rw [neg_mul,Real.rpow_neg (by norm_num : (0:ℝ)≤2),one_div,inv_inv]
  have us : (2:ℝ)^(-4*s) = u2 s ^ 2 := by
    unfold u2
    rw [sq,← Real.rpow_add (by norm_num : (0:ℝ)<2)]
    congr 1; ring
  unfold total R diagVal ratio numerator
  rw [w,us,show (2:ℝ)^(-2*s) = u2 s by rfl,show 1-u2 s^2 = (1-u2 s)*(1+u2 s) by ring]
  field_simp
  ring

lemma limQ {s : ℝ} (hs : s ∈ strip) :
    Tendsto (fun q => norm s q * Q s q) along (𝓝 (numerator s)) := by
  have a := hs.1
  have v := vanish (by linarith : 0 < 2*s)
  have t := (((squareLimit (fullSeries hs)).comp topM).sub (diagLim hs)).add
    ((((tendsto_const_nhds (x := (1:ℝ))).sub v).const_mul 2).mul ((wLim hs).sub v))
  rw [closed hs] at t
  apply (t.mono_left (show along ≤ atTop from inf_le_left)).congr'
  filter_upwards [primes] with q h
  rw [normQ,correction s h.1,off,(oldq h.1 h.2 s).2]
  rfl

lemma inverse (q : ℕ) : powN q 1 = (size q)⁻¹ := by
  change size q ^ (-(1:ℝ)) = _
  rw [Real.rpow_neg (sizePos q).le,Real.rpow_one]
lemma combine (q : ℕ) (a b : ℝ) : powN q a * powN q b = powN q (a+b) := by
  unfold powN; rw [← Real.rpow_add (by positivity : 0 < (q:ℝ)+1),neg_add]
lemma exactCross (s : ℝ) {q : ℕ} (hp : Nat.Prime (q+1)) (large : 2 ≤ q) :
    cross (M q) (scaled s q) / size q =
    (sumTo (base s) q * powN q (1-s))^2 * powN q (2*s-1) -
    sumTo (diag s) q * powN q 1 +
    2*(1-powN q (2*s))*(sumTo (base s) q * powN q (1-s) - powN q 1) := by
  have x : powN q (1-s)^2 * powN q (2*s-1) = powN q 1 := by
    rw [square,combine,show 2*(1-s)+(2*s-1)=1 by ring]
  have y : size q^s * powN q 1 = powN q (1-s) := by
    change size q ^ s * size q ^ (-(1:ℝ)) = size q ^ (-(1-s))
    rw [← Real.rpow_add (sizePos q),show s + -1 = -(1-s) by ring]
  rw [crossIdentity s hp large,div_eq_mul_inv,← inverse,mul_pow,
      mul_assoc _ (powN q (1-s)^2),x,← y,← square s q]
  linear_combination (2 * (sumTo (base s) q * powN q s - 1) * powN q 1) * (cancel s q)

lemma limCross {s : ℝ} (hs : s ∈ strip) :
    Tendsto (fun q => cross (M q) (scaled s q) / size q) along (𝓝 (2 * coeff s)) := by
  have a := hs.1
  have v := vanish (by linarith : 0<2*s-1)
  have u := vanish (by linarith : 0<2*s)
  have b := baseLim hs
  have i := vanish zero_lt_one
  have t := (((b.pow 2).mul v).sub ((diagLim hs).mul i)).add
    ((((tendsto_const_nhds (x := (1:ℝ))).sub u).const_mul 2).mul (b.sub i))
  simp only [mul_zero,sub_zero,mul_one,zero_add] at t
  apply (t.mono_left (show along ≤ atTop from inf_le_left)).congr'
  filter_upwards [primes] with q h
  exact (exactCross s h.1 h.2).symm

lemma limE {s : ℝ} (hs : s ∈ strip) :
    Tendsto (fun q => norm s q * E s q) along (𝓝 (denominator s)) := by
  have h : Tendsto (fun q : ℕ => size q / (2*(q:ℝ))) atTop (𝓝 (1/2)) := by
    have v := (tendsto_const_nhds (x := (1:ℝ))).div_atTop
      (tendsto_natCast_atTop_atTop (R:=ℝ))
    have l := (((tendsto_const_nhds (x:=(1:ℝ))).add v).div_const 2)
    rw [add_zero] at l
    apply l.congr'
    filter_upwards [eventually_gt_atTop 0] with q hq
    have p : (0:ℝ) < q := by positivity
    unfold size; field_simp
  have t := (((edgeLimit hs).comp topM).mono_left (show along ≤ atTop from inf_le_left)).mul
    ((limCross hs).mul (h.mono_left (show along ≤ atTop from inf_le_left)))
  rw [show mass s * (2*coeff s * (1/2)) = denominator s by unfold coeff denominator; ring] at t
  apply t.congr'
  filter_upwards with q
  rw [normE,Function.comp_apply]
  have := sizePos q
  field_simp
end Arrival
