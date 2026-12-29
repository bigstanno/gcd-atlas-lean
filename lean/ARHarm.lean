import AQMain

noncomputable section
namespace Pairing.Work.Growth
open Finset
set_option maxHeartbeats 1200000

/-- Generalized harmonic sum, with the first label indexed by zero. -/
def arH (m : ℕ) (s : ℝ) := ∑ i ∈ range m, ahPower 1 s i

theorem arHSucc (m : ℕ) (s : ℝ) :
    arH (m+1) s = arH m s + 1 / ((m:ℝ)+1)^s := by
  rw [arH,sum_range_succ,arH,ahPower,Nat.cast_one,
    Real.div_rpow (by norm_num) (by positivity),Real.one_rpow]

/-- Concavity of the complementary power, including the zero left endpoint. -/
private theorem arTangent {s x y : ℝ} (hs : 0 < s) (su : s < 1) (hx : 0 < x)
    (hy : 0 ≤ y) :
    y^(1-s) ≤ x^(1-s) + (1-s)*(y-x)/x^s := by
  have h : -1 ≤ y/x-1 := by linarith only [div_nonneg hy hx.le]
  have w := rpow_one_add_le_one_add_mul_self h (sub_nonneg.mpr su.le) (sub_le_self 1 hs.le)
  rw [show 1+(y/x-1) = y/x by ring, Real.div_rpow hy hx.le, div_le_iff₀ (by positivity)] at w
  refine w.trans_eq ?_
  rw [Real.rpow_sub hx, Real.rpow_one]
  field_simp

/-- Sum the right-hand unit intervals after an exact prefix of length K. -/
theorem arHLower {K m : ℕ} {s : ℝ} (kp : 1 ≤ K) (le : K ≤ m) (sp : 0 < s) (su : s < 1) :
    ((m:ℝ)+1)^(1-s) - ((K:ℝ)+1)^(1-s) ≤ (1-s)*(arH m s - arH K s) := by
  induction m, le using Nat.le_induction with
  | base => simp
  | succ m hm ih =>
    have mp : (1:ℝ) ≤ m := by exact_mod_cast kp.trans hm
    have h := arTangent sp su (show 0 < (m:ℝ)+1 by linarith only [mp])
      (show 0 ≤ (m:ℝ)+1+1 by positivity)
    rw [show (m:ℝ)+1+1-(m+1) = 1 by ring, div_eq_mul_inv] at h
    rw [arHSucc, Nat.cast_succ, one_div]
    linarith only [h,ih]

/-- Sum the left-hand unit intervals after an exact prefix of length K. -/
theorem arHUpper {K m : ℕ} {s : ℝ} (kp : 1 ≤ K) (le : K ≤ m) (sp : 0 < s) (su : s < 1) :
    (1-s)*(arH m s - arH K s) ≤ (m:ℝ)^(1-s) - (K:ℝ)^(1-s) := by
  induction m, le using Nat.le_induction with
  | base => simp
  | succ m hm ih =>
    have mp : (1:ℝ) ≤ m := by exact_mod_cast kp.trans hm
    have h := arTangent sp su (show 0 < (m:ℝ)+1 by linarith only [mp]) (Nat.cast_nonneg m)
    rw [show (m:ℝ) - (m+1) = -1 by ring, div_eq_mul_inv] at h
    rw [arHSucc, Nat.cast_succ, one_div]
    linarith only [h,ih]

#print axioms arHSucc
#print axioms arHLower
#print axioms arHUpper
end Pairing.Work.Growth
