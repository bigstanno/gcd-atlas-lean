import Ordinary
open Atlas Filter Set
open scoped Topology
noncomputable section
namespace Arrival
def base (s : ℝ) (i : ℕ) := par s i * powN i s
def sumTo (v : ℕ → ℝ) (q : ℕ) := ∑ i ∈ Finset.range (M q), v i
def diag (s : ℝ) (i : ℕ) := (base s i)^2

lemma mSize (q : ℕ) : size (M q) = 2 * size q := by simp [size,M]; ring
lemma twice (q : ℕ) (s : ℝ) : powN (M q) s = (2:ℝ)^(-s) * powN q s := by
  change size (M q)^(-s) = _ * size q^(-s)
  rw [mSize,Real.mul_rpow (by norm_num) (sizePos q).le]

lemma paritySum (s c : ℝ) (q : ℕ) :
    sumTo (fun i => (if i%2=0 then 1 else c)*powN i s) q =
    harmonic s (M q) + (c-1)*2^(-s)*harmonic s q := by
  induction q with
  | zero => simp [sumTo,M,harmonic,powN]
  | succ q ih =>
    unfold sumTo harmonic at *
    rw [show M (q+1) = M q + 1 + 1 by unfold M; omega,
      Finset.sum_range_succ,Finset.sum_range_succ,ih,
      Finset.sum_range_succ (n := M q+1), Finset.sum_range_succ (n := M q),
      Finset.sum_range_succ (n := q)]
    simp only [show ¬M q%2=0 by unfold M; omega,show (M q+1)%2=0 by unfold M; omega,
      ite_true,ite_false,twice]
    have h := twice q s
    unfold powN at *
    rw [h]; ring

lemma wLim {s : ℝ} (hs : s ∈ strip) :
    Tendsto (sumTo (w s)) atTop (𝓝 (zetaPos (2*s) + (weight s-1)*u2 s*zetaPos (2*s))) := by
  have t : 1 < 2*s := by linarith [hs.1]
  have z : Tendsto (harmonic (2*s)) atTop (𝓝 (zetaPos (2*s))) := (seriesSum t).hasSum.tendsto_sum_nat
  apply ((z.comp topM).add (z.const_mul ((weight s-1)*u2 s))).congr'
  filter_upwards with q
  unfold w par
  simpa only [Function.comp_apply,u2,neg_mul] using (paritySum (2*s) (weight s) q).symm

def diagVal (s : ℝ) := zetaPos (2*s) + (weight s^2-1)*u2 s*zetaPos (2*s)
lemma diagLim {s : ℝ} (hs : s ∈ strip) :
    Tendsto (sumTo (diag s)) atTop (𝓝 (diagVal s)) := by
  have t : 1 < 2*s := by linarith [hs.1]
  have z : Tendsto (harmonic (2*s)) atTop (𝓝 (zetaPos (2*s))) := (seriesSum t).hasSum.tendsto_sum_nat
  apply ((z.comp topM).add (z.const_mul ((weight s^2-1)*u2 s))).congr'
  filter_upwards with q
  have e (i : ℕ) : diag s i = (if i%2=0 then 1 else weight s^2)*powN i (2*s) := by
    rw [diag,base,mul_pow,square,par]; split <;> simp
  unfold sumTo
  simp_rw [e]
  simpa only [sumTo,Function.comp_apply,u2,neg_mul] using (paritySum (2*s) (weight s^2) q).symm

lemma harmLim {s : ℝ} (hs : s ∈ strip) :
    Tendsto (fun q => harmonic s q * powN q (1-s)) atTop (𝓝 (1/(1-s))) := by
  have a : 0<s := by linarith [hs.1]
  have v := vanish (sub_pos.mpr hs.2)
  let U (q : ℕ) := harmonic s q + Euler.E s (size q)
  have vU : Tendsto (fun q => U q * powN q (1-s)) atTop (𝓝 0) := by
    let c := harmonic s 0 + Euler.E s (size 0)
    have l := v.const_mul (c + Euler.err s (size 0))
    have h := v.const_mul c
    rw [mul_zero] at l h
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le l h
    · exact fun q => mul_le_mul_of_nonneg_right
        (Euler.prefixBox a hs.2.ne 0 q (by omega)).lower (pos _ _).le
    · exact fun q => mul_le_mul_of_nonneg_right
        (Euler.prefixBox a hs.2.ne 0 q (by omega)).upper (pos _ _).le
  have sm := (((vanish a).div_const 2).sub
    (((vanish (show 0<s+1 by linarith)).const_mul (-s)).div_const 12)).mul v
  have lim := (vU.sub sm).add (tendsto_const_nhds (x := 1/(1-s)))
  simp only [mul_zero,sub_zero,zero_add] at lim
  apply lim.congr'
  filter_upwards with q
  have h := cancel (1-s) q
  have id : Euler.primF s (size q) = size q^(1-s)/(1-s) := by
    unfold Euler.primF Euler.f; rw [neg_sub]
  unfold U Euler.E Euler.g
  rw [id]
  change (harmonic s q + (-(size q^(1-s)/(1-s)) + powN q s / 2 -
    -s*powN q (s+1)/12))*powN q (1-s) - _ + _ = _
  linear_combination -(1/(1-s)) * h

def coeff (s : ℝ) := ((2:ℝ)^s + 2^(-s))/(1-s)
lemma baseLim {s : ℝ} (hs : s ∈ strip) :
    Tendsto (fun q => sumTo (base s) q * powN q (1-s)) atTop (𝓝 (coeff s)) := by
  let a := (2:ℝ)^(1-s)
  let b := (weight s-1)*2^(-s)
  have h := harmLim hs
  have lim := ((h.comp topM).const_mul a).add (h.const_mul b)
  have ab : a+b = (2:ℝ)^s + 2^(-s) := by
    unfold a b weight
    rw [sub_mul,← Real.rpow_add (by norm_num : (0:ℝ)<2),
      show 2*s + -s = s by ring,show 1-s = 1 + -s by ring,
      Real.rpow_add (by norm_num : (0:ℝ)<2),Real.rpow_one]; ring
  rw [← add_mul,ab,← mul_div_assoc,mul_one] at lim
  apply lim.congr'
  filter_upwards with q
  rw [Function.comp_apply,twice]
  unfold base par
  rw [paritySum]
  have e : a * (2:ℝ)^(-(1-s)) = 1 := by
    unfold a; rw [← Real.rpow_add (by norm_num : (0:ℝ)<2),add_neg_cancel,Real.rpow_zero]
  unfold b
  linear_combination (harmonic s (M q)*powN q (1-s))*e
end Arrival
