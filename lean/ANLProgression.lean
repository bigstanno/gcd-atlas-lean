import ANExact

noncomputable section
namespace Pairing.Work.Growth
open Finset
set_option maxHeartbeats 1600000

private def anlSum (s : ℝ) (r : ℕ) : ℝ :=
  ∑ i ∈ range r, 1 / (((i:ℝ)+1)^s)

/-- Concavity of the complementary power, including the zero left endpoint. -/
private theorem anlTangent {s x y : ℝ} (hs : 0 < s) (su : s < 1) (hx : 0 < x)
    (hy : 0 ≤ y) :
    y^(1-s) ≤ x^(1-s) + (1-s)*(y-x)/x^s := by
  have h : -1 ≤ y/x-1 := by linarith only [div_nonneg hy hx.le]
  have w := rpow_one_add_le_one_add_mul_self h (sub_nonneg.mpr su.le) (sub_le_self 1 hs.le)
  rw [show 1+(y/x-1) = y/x by ring, Real.div_rpow hy hx.le, div_le_iff₀ (by positivity)] at w
  refine w.trans_eq ?_
  rw [Real.rpow_sub hx, Real.rpow_one]
  field_simp

private theorem anlSumLo {s : ℝ} (hs : 0 < s) (su : s < 1) (r : ℕ) :
    ((r:ℝ)+1)^(1-s)-1 ≤ (1-s)*anlSum s r := by
  induction r with
  | zero => simp [anlSum]
  | succ r ih =>
    have h := anlTangent hs su (show 0 < (r:ℝ)+1 by positivity)
      (show 0 ≤ (r:ℝ)+1+1 by positivity)
    rw [show (r:ℝ)+1+1-(r+1) = 1 by ring, div_eq_mul_inv] at h
    unfold anlSum at ih ⊢
    rw [sum_range_succ, Nat.cast_succ, one_div]
    linarith only [h,ih]

private theorem anlLineEq (n c : ℕ) (hc : 1 ≤ c) (s : ℝ) :
    ahLine n c s = ((n:ℝ)/c)^s * anlSum s ((n-1)/c) := by
  have eq (i : ℕ) : (if c ∣ i+1 then ahPower n s i else 0) = ahPower n s i * abHit c i := by
    simp [abHit]
  unfold ahLine anlSum
  simp only [eq]
  rw [abHitSum, mul_sum]
  refine sum_congr rfl fun k _ => ?_
  have kp := Nat.mul_pos hc (Nat.succ_pos k)
  rw [ahPower, ← Nat.cast_add_one, Nat.sub_add_cancel kp, Nat.cast_mul, Nat.cast_add_one,
    ← div_div, Real.div_rpow (by positivity) (by positivity), one_div]
  exact div_eq_mul_inv _ _

private theorem anlRect {n c : ℕ} (hn : 4 ≤ n) (hc : 1 ≤ c) :
    ((↑((n-1)/c : ℕ) : ℝ) ≤ (n:ℝ)/c) ∧
      (n:ℝ)/c ≤ (↑((n-1)/c : ℕ) : ℝ) + 1 := by
  have cp : (0:ℝ) < c := by exact_mod_cast hc
  constructor
  · rw [le_div_iff₀ cp, mul_comm]
    exact_mod_cast (Nat.mul_div_le (n-1) c).trans (Nat.sub_le n 1)
  · rw [div_le_iff₀ cp, mul_comm]
    have t := Nat.lt_mul_div_succ (n-1) hc
    exact_mod_cast (show n ≤ c*((n-1)/c+1) by omega)

private theorem anlScale {n c : ℕ} (hn : 4 ≤ n) (hc : 1 ≤ c) (s : ℝ) :
    (c:ℝ) * ((n:ℝ)/c)^s * ((n:ℝ)/c)^(1-s) = n := by
  have cp : (0:ℝ) < c := by exact_mod_cast hc
  have np : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  rw [mul_assoc, ← Real.rpow_add (div_pos np cp), show s+(1-s) = 1 by ring, Real.rpow_one,
    mul_div_cancel₀ _ cp.ne']

/-- The uncut progression pays for its lower endpoint only once. -/
theorem anlLineLo {n c : ℕ} (hn : 4 ≤ n) (hc : 1 ≤ c) {s : ℝ} (hs : 0 < s) (su : s < 1) :
    (n:ℝ) - (n:ℝ)^s * (c:ℝ)^(1-s) ≤
      ((c:ℝ)*(1-s))*ahLine n c s := by
  have cp : (0:ℝ) < c := by exact_mod_cast hc
  have h : ((n:ℝ)/c)^(1-s)-1 ≤ (1-s)*anlSum s ((n-1)/c) := by
    have t := Real.rpow_le_rpow (by positivity) (anlRect hn hc).2 (sub_nonneg.mpr su.le)
    linarith only [t,anlSumLo hs su ((n-1)/c)]
  have cost : (c:ℝ)*((n:ℝ)/c)^s = (n:ℝ)^s * (c:ℝ)^(1-s) := by
    rw [Real.div_rpow (by positivity) cp.le, Real.rpow_sub cp, Real.rpow_one]
    ring
  have t := mul_le_mul_of_nonneg_left h (show 0 ≤ (c:ℝ)*((n:ℝ)/c)^s by positivity)
  rw [mul_sub, anlScale hn hc] at t
  rw [anlLineEq n c hc]
  linarith only [t,cost]

theorem anlEach {n d e : ℕ} (hn : 4 ≤ n) (hd : 1 ≤ d) (he : 1 ≤ e)
    {a : ℝ} (ha : 0 < a) (au : 2*a < 1) :
    (n:ℝ)*(afJ a e / (e:ℝ)) - anRate e a*(n:ℝ)^(2*a)*(d:ℝ)^(1-2*a) ≤
      (d:ℝ)*(1-2*a) * (afJ a e * ahLine n (d*e) (2*a)) := by
  have er : (0:ℝ) < e := by exact_mod_cast he
  have lo := anlLineLo hn (Nat.mul_pos hd he) (by positivity : 0 < 2*a) au
  have eq : anRate e a = afJ a e / (e:ℝ) * (e:ℝ)^(1-2*a) := by
    rw [anRate, Real.rpow_sub er, Real.rpow_one]
    field_simp
  calc
    _ = afJ a e / (e:ℝ) * ((n:ℝ) - (n:ℝ)^(2*a)*(↑(d*e : ℕ):ℝ)^(1-2*a)) := by
      rw [eq, Nat.cast_mul, Real.mul_rpow (by positivity) (by positivity)]
      ring
    _ ≤ _ := by
      refine (mul_le_mul_of_nonneg_left lo (div_nonneg (afJPos ha he).le er.le)).trans_eq ?_
      rw [Nat.cast_mul]
      field_simp

#print axioms anlLineLo
#print axioms anlEach
end Pairing.Work.Growth
