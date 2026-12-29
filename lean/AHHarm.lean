import AFFinal
import Mathlib.Analysis.Convex.SpecificFunctions.Basic

noncomputable section
namespace Pairing.Work.Growth
open Finset
set_option maxHeartbeats 1000000

def ahPower (n : ℕ) (s : ℝ) (i : ℕ) := ((n:ℝ) / ((i:ℝ)+1))^s

def ahLine (n c : ℕ) (s : ℝ) :=
  ∑ i ∈ Finset.range (n-1), if c ∣ i+1 then ahPower n s i else 0

private def ahSum (s : ℝ) (r : ℕ) : ℝ :=
  ∑ i ∈ range r, 1 / (((i:ℝ)+1)^s)

/-- Concavity of the complementary power, including the zero left endpoint. -/
private theorem ahTangent {s x y : ℝ} (hs : 0 < s) (su : s < 1) (hx : 0 < x)
    (hy : 0 ≤ y) :
    y^(1-s) ≤ x^(1-s) + (1-s)*(y-x)/x^s := by
  have h : -1 ≤ y/x-1 := by linarith only [div_nonneg hy hx.le]
  have w := rpow_one_add_le_one_add_mul_self h (sub_nonneg.mpr su.le) (sub_le_self 1 hs.le)
  rw [show 1+(y/x-1) = y/x by ring, Real.div_rpow hy hx.le, div_le_iff₀ (by positivity)] at w
  refine w.trans_eq ?_
  rw [Real.rpow_sub hx, Real.rpow_one]
  field_simp

private theorem ahSumHi {s : ℝ} (hs : 0 < s) (su : s < 1) (r : ℕ) :
    (1-s)*ahSum s r ≤ (r:ℝ)^(1-s) := by
  induction r with
  | zero =>
    simp [ahSum, Real.zero_rpow (sub_ne_zero.mpr su.ne')]
  | succ r ih =>
    have h := ahTangent hs su (show 0 < (r:ℝ)+1 by positivity) (Nat.cast_nonneg r)
    rw [show (r:ℝ) - (r+1) = -1 by ring, div_eq_mul_inv] at h
    unfold ahSum at ih ⊢
    rw [sum_range_succ, Nat.cast_succ, one_div]
    linarith only [h,ih]

private theorem ahSumLo {s : ℝ} (hs : 0 < s) (su : s < 1) (r : ℕ) :
    ((r:ℝ)+1)^(1-s)-1 ≤ (1-s)*ahSum s r := by
  induction r with
  | zero => simp [ahSum]
  | succ r ih =>
    have h := ahTangent hs su (show 0 < (r:ℝ)+1 by positivity)
      (show 0 ≤ (r:ℝ)+1+1 by positivity)
    rw [show (r:ℝ)+1+1-(r+1) = 1 by ring, div_eq_mul_inv] at h
    unfold ahSum at ih ⊢
    rw [sum_range_succ, Nat.cast_succ, one_div]
    linarith only [h,ih]

private theorem ahLineEq (n c : ℕ) (hc : 1 ≤ c) (s : ℝ) :
    ahLine n c s = ((n:ℝ)/c)^s * ahSum s ((n-1)/c) := by
  have eq (i : ℕ) : (if c ∣ i+1 then ahPower n s i else 0) = ahPower n s i * abHit c i := by
    simp [abHit]
  unfold ahLine ahSum
  simp only [eq]
  rw [abHitSum, mul_sum]
  refine sum_congr rfl fun k _ => ?_
  have kp := Nat.mul_pos hc (Nat.succ_pos k)
  rw [ahPower, ← Nat.cast_add_one, Nat.sub_add_cancel kp, Nat.cast_mul, Nat.cast_add_one,
    ← div_div, Real.div_rpow (by positivity) (by positivity), one_div]
  exact div_eq_mul_inv _ _

private theorem ahRect {n c : ℕ} (hn : 4 ≤ n) (hc : 1 ≤ c) :
    ((↑((n-1)/c : ℕ) : ℝ) ≤ (n:ℝ)/c) ∧
      (n:ℝ)/c ≤ (↑((n-1)/c : ℕ) : ℝ) + 1 := by
  have cp : (0:ℝ) < c := by exact_mod_cast hc
  constructor
  · rw [le_div_iff₀ cp, mul_comm]
    exact_mod_cast (Nat.mul_div_le (n-1) c).trans (Nat.sub_le n 1)
  · rw [div_le_iff₀ cp, mul_comm]
    have t := Nat.lt_mul_div_succ (n-1) hc
    exact_mod_cast (show n ≤ c*((n-1)/c+1) by omega)

private theorem ahScale {n c : ℕ} (hn : 4 ≤ n) (hc : 1 ≤ c) (s : ℝ) :
    (c:ℝ) * ((n:ℝ)/c)^s * ((n:ℝ)/c)^(1-s) = n := by
  have cp : (0:ℝ) < c := by exact_mod_cast hc
  have np : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  rw [mul_assoc, ← Real.rpow_add (div_pos np cp), show s+(1-s) = 1 by ring, Real.rpow_one,
    mul_div_cancel₀ _ cp.ne']

/-- Uniform upper bound on the normalized s-moment of a progression. -/
theorem ahLineHi {n c : ℕ} (hn : 4 ≤ n) (hc : 1 ≤ c) {s : ℝ} (hs : 0 < s) (su : s < 1) :
    ((c:ℝ)*(1-s))*ahLine n c s ≤ n := by
  have h := (ahSumHi hs su ((n-1)/c)).trans
    (Real.rpow_le_rpow (by positivity) (ahRect hn hc).1 (sub_nonneg.mpr su.le))
  rw [ahLineEq n c hc]
  refine le_trans ?_ (ahScale hn hc s).le
  rw [mul_mul_mul_comm]
  exact mul_le_mul_of_nonneg_left h (by positivity)

/-- Drop the heaviest possible label to cover one arbitrary deletion.
The lower bound also applies when there is no multiple below n. -/
theorem ahLineLo {n c : ℕ} (hn : 4 ≤ n) (hc : 1 ≤ c) {s : ℝ} (hs : 0 < s) (su : s < 1) :
    (n:ℝ) - 2*(n:ℝ)^s * (c:ℝ)^(1-s) ≤
      ((c:ℝ)*(1-s))*(ahLine n c s - ((n:ℝ)/c)^s) := by
  have cp : (0:ℝ) < c := by exact_mod_cast hc
  have h : ((n:ℝ)/c)^(1-s)-2 ≤ (1-s)*(ahSum s ((n-1)/c)-1) := by
    have t := Real.rpow_le_rpow (by positivity) (ahRect hn hc).2 (sub_nonneg.mpr su.le)
    linarith only [t,ahSumLo hs su ((n-1)/c),hs]
  have cost : (c:ℝ)*((n:ℝ)/c)^s = (n:ℝ)^s * (c:ℝ)^(1-s) := by
    rw [Real.div_rpow (by positivity) cp.le, Real.rpow_sub cp, Real.rpow_one]
    ring
  have t := mul_le_mul_of_nonneg_left h (show 0 ≤ (c:ℝ)*((n:ℝ)/c)^s by positivity)
  rw [mul_sub, ahScale hn hc] at t
  rw [ahLineEq n c hc]
  linarith only [t,cost]

#print axioms ahLineHi
#print axioms ahLineLo
end Pairing.Work.Growth
