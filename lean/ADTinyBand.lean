import ADTiny

noncomputable section
namespace Pairing.Work.Growth
open Finset
set_option maxHeartbeats 3600000
set_option maxRecDepth 16000

private theorem adChargeMono (m : ℕ) {t u : ℕ} (h : t ≤ u) :
    adCharge m (t^2) ≤ adCharge m (u^2) := by
  rw [adChargeEq, adChargeEq]
  refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
  by_cases diag : i = j
  · simp [diag]
  rw [ite_eq_right diag, ite_eq_right diag, adFee, adFee]
  have hh := Nat.pow_le_pow_left h 2
  split_ifs <;> first | exact Nat.zero_le _ | exact Nat.le_refl _ | omega

/-- Freeze the eligible pairs at the right end before testing each integer cutoff. -/
private theorem adBandBill {p q t : ℕ} (hp : p.Prime) (hq : q.Prime) (pg : 3 ≤ p)
    (le : p ≤ q) (small : q < 11) (lo : min (adNext p q) (3*p) ≤ t) (hi : t ≤ 4*p) :
    let m := 2*(p*q)-1
    adCharge m (t^2)*t^2*(t+2*p) < 400000*(m-1)*(t-2*p) := by
  dsimp only
  refine lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
    (adChargeMono _ hi))) ?_
  have ps := adTinyPrime hp pg (lt_of_le_of_lt le small)
  have qs := adTinyPrime hq (pg.trans le) small
  rcases ps with rfl|rfl|rfl <;> rcases qs with rfl|rfl|rfl
  all_goals try exact False.elim (by revert le; decide)
  · rw [show adCharge (2*(3*3)-1) ((4*3)^2) = 14516 by decide +kernel]
    change 9 ≤ t at lo
    interval_cases t <;> decide
  · rw [show adCharge (2*(3*5)-1) ((4*3)^2) = 24002 by decide +kernel]
    change 9 ≤ t at lo
    interval_cases t <;> decide
  · rw [show adCharge (2*(3*7)-1) ((4*3)^2) = 17748 by decide +kernel]
    change 9 ≤ t at lo
    interval_cases t <;> decide
  · rw [show adCharge (2*(5*5)-1) ((4*5)^2) = 9052 by decide +kernel]
    change 15 ≤ t at lo
    interval_cases t <;> decide
  · rw [show adCharge (2*(5*7)-1) ((4*5)^2) = 16984 by decide +kernel]
    change 14 ≤ t at lo
    interval_cases t <;> decide
  · rw [show adCharge (2*(7*7)-1) ((4*7)^2) = 6630 by decide +kernel]
    change 21 ≤ t at lo
    interval_cases t <;> decide

private theorem adBandLog {x y : ℝ} (hy : 0 < y) (h : y ≤ x) :
    2*(x-y)/(x+y) ≤ Real.log (x/y) := by
  have hx := hy.trans_le h
  have hpos : 0 ≤ x/y - 1 := sub_nonneg.mpr ((one_le_div hy).mpr h)
  have hl := Real.le_log_one_add_of_nonneg hpos
  rw [show 1 + (x/y - 1) = x/y by ring] at hl
  rw [show x/y - 1 + 2 = (x+y)/y by field_simp; ring] at hl
  apply le_trans _ hl
  apply le_of_eq
  field_simp

private theorem adBandTransfer {m p t s a : ℕ} (hm : 1 ≤ m) (hp : 0 < p)
    (ht : 2*p < t) (ha : 2 ≤ a)
    (good : s*t^2*(t+2*p) < 400000*(m-1)*(t-2*p)) :
    (s:ℝ)*((t:ℝ)^2 / (25000*a)) <
      (((m:ℝ)-1) * (8 * Real.log ((t:ℝ)/(2*p)))) / a := by
  have h : (s:ℝ)*(t:ℝ)^2*(t+2*(p:ℝ)) < 400000*((m:ℝ)-1)*((t:ℝ)-2*p) := by
    have e := Nat.cast_lt (α:=ℝ) |>.mpr good
    push_cast [Nat.cast_sub hm,Nat.cast_sub ht.le] at e
    exact e
  have ap : 0 < (a:ℝ) := by exact_mod_cast (show 0 < a by omega)
  have tp : 0 < (t:ℝ) := by exact_mod_cast (show 0 < t by omega)
  have mp : 0 ≤ (m:ℝ)-1 := sub_nonneg.mpr (by exact_mod_cast hm)
  have lower := adBandLog (by positivity : 0 < 2*(p:ℝ))
    (by exact_mod_cast ht.le : 2*(p:ℝ) ≤ t)
  calc
    (s:ℝ)*((t:ℝ)^2 / (25000*a)) <
        (((m:ℝ)-1) * (8 * (2*((t:ℝ)-2*p)/(t+2*(p:ℝ))))) / a := by
      field_simp
      linarith only [h]
    _ ≤ _ := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left lower (by norm_num)) mp) ap.le

/-- Uniform in the old edge denominator and every integer root from adNext to 4p. -/
theorem adTinyBand {p q t : ℕ} (hp : p.Prime) (hq : q.Prime)
    (pg : 3 ≤ p) (le : p ≤ q) (small : q < 11) (lo : min (adNext p q) (3*p) ≤ t) (hi : t ≤ 4*p) :
    let m := 2*(p*q)-1
    ∀ a : ℕ, 2 ≤ a → Study03.total (m:=m) (fun i j =>
      max (Real.log (((t:ℝ)^2 / a) / ((aaDen i m : ℝ) * aaDen j m))) 0) <
      (((m:ℝ)-1) * (8 * Real.log ((t:ℝ)/(2*p)))) / a := by
  dsimp only
  intro a ha
  have hh := (adBounds pg le).1
  have ht : 2*p < t := by omega
  have h := Nat.mul_le_mul pg (pg.trans le)
  have good := adBandBill hp hq pg le small lo hi
  dsimp only at good
  rw [adChargeEq] at good
  exact (adTotalFee (by omega) ha).trans_lt
    (adBandTransfer (by omega) hp.pos ht ha good)

#print axioms adTinyBand
end Pairing.Work.Growth


