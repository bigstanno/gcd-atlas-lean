import ADSmall
import ADOrder

noncomputable section
namespace Pairing.Work.Growth
open Finset
set_option maxHeartbeats 2200000

private theorem adLogLinear {y : ℝ} (hy : 0 < y) :
    Real.log y ≤ 2*y/5 := by
  have h : Real.log (5/2) ≤ 1 := (Real.log_le_iff_le_exp (by norm_num)).mpr
    (by linarith [Real.exp_one_gt_d9])
  have h' := Real.log_le_sub_one_of_pos (show 0 < y/(5/2) by positivity)
  rw [Real.log_div hy.ne' (by norm_num)] at h'
  linarith only [h, h']

private theorem adLogLower {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    (x-y)/x ≤ Real.log (x/y) := by
  have h := Real.log_le_sub_one_of_pos (div_pos hy hx)
  rw [Real.log_div hy.ne' hx.ne'] at h
  rw [Real.log_div hx.ne' hy.ne', sub_div, div_self hx.ne']
  linarith only [h]

private theorem adFeeBound {t a b : ℕ} (ht : 0 < t) (ha : 2 ≤ a) (hb : 0 < b) :
    max (Real.log (((t:ℝ)^2 / a) / b)) 0 ≤
      (adFee (t^2) b : ℝ) * ((t:ℝ)^2 / (25000*a)) := by
  have ap : 0 < (a:ℝ) := by exact_mod_cast (show 0 < a by omega)
  have bp : 0 < (b:ℝ) := Nat.cast_pos.mpr hb
  refine max_le ?_ (by positivity)
  by_cases cut : 2*b ≤ t^2
  · have fee : (10000:ℝ) ≤ (b:ℝ) * adFee (t^2) b := by
      rw [adFee,ite_eq_left cut]
      exact_mod_cast (Nat.lt_mul_div_succ 10000 hb).le
    refine (adLogLinear (by positivity)).trans ?_
    field_simp
    linarith only [fee]
  · have h : (t:ℝ)^2 ≤ (a:ℝ)*b := by
      exact_mod_cast (le_trans (le_of_not_ge cut) (Nat.mul_le_mul_right b ha))
    have e : ((t:ℝ)^2/a)/b ≤ 1 := by
      rw [div_le_one bp,div_le_iff₀ ap,mul_comm]
      exact h
    exact (Real.log_nonpos (by positivity) e).trans (by positivity)

theorem adTotalFee {m t a : ℕ} (ht : 0 < t) (ha : 2 ≤ a) :
    Study03.total (m:=m) (fun i j =>
      max (Real.log (((t:ℝ)^2 / a) / ((aaDen i m : ℝ) * aaDen j m))) 0) ≤
      (↑(∑ i : Fin m, ∑ j : Fin m, if i=j then 0 else
        adFee (t^2) (aaDen i m * aaDen j m) : ℕ) : ℝ) * ((t:ℝ)^2 / (25000*a)) := by
  simp only [Study03.total,Nat.cast_sum,sum_mul]
  refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
  rw [Study03.off,Nat.cast_ite]
  by_cases h : i=j
  · simp [h]
  · rw [ite_eq_right h,ite_eq_right h,← Nat.cast_mul]
    exact adFeeBound ht ha (Nat.pos_of_mul_pos_left (acDenPos m i j i j))

private theorem adTinyTransfer {m p t s a : ℕ} (hm : 1 ≤ m) (hp : 0 < p)
    (ht : 2*p < t) (ha : 2 ≤ a)
    (good : s*t^3 < 200000*(m-1)*(t-2*p)) :
    (s:ℝ)*((t:ℝ)^2 / (25000*a)) <
      (((m:ℝ)-1) * (8 * Real.log ((t:ℝ)/(2*p)))) / a := by
  have h : (s:ℝ)*(t:ℝ)^3 < 200000*((m:ℝ)-1)*((t:ℝ)-2*p) := by
    have e := Nat.cast_lt (α:=ℝ) |>.mpr good
    push_cast [Nat.cast_sub hm,Nat.cast_sub ht.le] at e
    exact e
  have ap : 0 < (a:ℝ) := by exact_mod_cast (show 0 < a by omega)
  have tp : 0 < (t:ℝ) := by exact_mod_cast (show 0 < t by omega)
  have mp : 0 ≤ (m:ℝ)-1 := sub_nonneg.mpr (by exact_mod_cast hm)
  calc
    (s:ℝ)*((t:ℝ)^2 / (25000*a)) <
        (((m:ℝ)-1) * (8 * (((t:ℝ)-2*p)/t))) / a := by
      field_simp
      linarith only [h]
    _ ≤ _ := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (adLogLower tp (by positivity)) (by norm_num)) mp) ap.le

/-- Uniformly in the old edge denominator, for all six small graphs. -/
theorem adTiny {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (pg : 3 ≤ p) (le : p ≤ q)
    (small : q < 11) :
    let m := 2*(p*q)-1
    let t := adNext p q
    ∀ a : ℕ, 2 ≤ a → Study03.total (m:=m) (fun i j =>
      max (Real.log (((t:ℝ)^2 / a) / ((aaDen i m : ℝ) * aaDen j m))) 0) <
      (((m:ℝ)-1) * (8 * Real.log ((t:ℝ)/(2*p)))) / a := by
  dsimp only
  intro a ha
  have ht := (adBounds pg le).1
  have h := Nat.mul_le_mul pg (pg.trans le)
  exact (adTotalFee (by omega) ha).trans_lt (adTinyTransfer (by omega) hp.pos ht ha
    (adSmall hp hq pg le small))

#print axioms adTotalFee
#print axioms adTiny
end Pairing.Work.Growth
