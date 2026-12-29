import AVMCredit
import AVUpper
noncomputable section
namespace Pairing.Work.Growth
open Finset Board Filter
open scoped Topology
set_option maxHeartbeats 3000000
variable {m n p q : ℕ} {a : ℝ}

variable {k d : ℕ} {w b B R H x : ℝ}

theorem avmRow (hq : q.Prime) (big : 25000 ≤ q) (ha : 0 < a) (hi : a ≤ 2/5)
    (hd : 1 ≤ d) (base : B ≤ ahB 6 a) (rp : 3/2 ≤ R)
    (rates : (∑ e ∈ (6:ℕ).divisors, anRate e a) ≤ R)
    (inf : ahB (6*q) a ≤ ahB 6 a * H)
    (bl : 0 ≤ b) (bu : b*H ≤ 1) (bp : 0 ≤ B)
    (root : x ≤ ((↑(6*q:ℕ):ℝ)/d)^(1-2*a))
    (win : R+(1-2*a) ≤ (1-b*H)*B*x) :
    let n := 6*q
    b^2*amMass n a ≤ ((d:ℝ)*(1-2*a))^2 * ahQ n (ahL n d a (2*a)) := by
  intro n
  have hn : 4 ≤ n := by unfold n; omega
  have au : 2*a < 1 := by linarith
  have dp : (0:ℝ) < d := by exact_mod_cast hd
  have np : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have sp := sub_nonneg.mpr bu
  have fac : (n:ℝ)^(2*a)*(d:ℝ)^(1-2*a)*((n:ℝ)/d)^(1-2*a) = n := by
    rw [mul_assoc,← Real.mul_rpow dp.le (by positivity),mul_div_cancel₀ _ dp.ne',
        ← Real.rpow_add np,show 2*a+(1-2*a)=1 by ring,Real.rpow_one]
  have fee : (R+(1-2*a))*((n:ℝ)^(2*a)*(d:ℝ)^(1-2*a)) ≤ (1-b*H)*ahB 6 a*(n:ℝ) := by
    have h : R+(1-2*a) ≤ (1-b*H)*B*((n:ℝ)/d)^(1-2*a) :=
      win.trans (mul_le_mul_of_nonneg_left root (mul_nonneg sp bp))
    refine le_trans ?_ (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left base sp) np.le)
    refine (mul_le_mul_of_nonneg_right h (by positivity : 0 ≤ (n:ℝ)^(2*a)*(d:ℝ)^(1-2*a))).trans_eq ?_
    rw [mul_assoc ((1-b*H)*B),mul_comm (((n:ℝ)/d)^(1-2*a)),fac]
  have full : (∑ e ∈ n.divisors, anRate e a) ≤ 4*R := by
    have t := asdRateSum Nat.prime_three hq le_rfl (by omega) ha (asmRate hi)
    rw [← mul_assoc] at t
    exact t.trans (by linarith only [rp])
  have pn := zero_le_one.trans (ahBOne hn ha)
  rw [amMass,← mul_pow,← max_eq_left (show 0 ≤ b*((n:ℝ)*ahB n a) by positivity)]
  have tp : 0 ≤ (d:ℝ)*(1-2*a) := mul_nonneg dp.le (by linarith)
  refine anSquared ?_ tp ?_
  · intro i
    unfold ahL ahPower
    split <;> positivity
  intro j
  have row := asdMix hn hd (show 6 ∣ n from dvd_mul_right 6 q) ha au
    (le_refl (0:ℝ)) zero_le_one full rates j
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (sum_le_sum (s:=range (n-1)) (fun i _ =>
    show (if i=j then (0:ℝ) else aoThin n d a i) ≤
      (if i=j then (0:ℝ) else ahL n d a (2*a) i) by
        split
        · exact le_rfl
        · exact (aoThinPoint hd ha i).1)) tp)
  change ahB n a ≤ ahB 6 a * H at inf
  linarith only [row,fee,mul_le_mul_of_nonneg_left inf (show 0 ≤ b*(n:ℝ) by positivity)]

theorem avmCap {y z t : ℝ} {i j : ℕ} (yp : 0 ≤ y) (yp' : 1 ≤ y)
    (zp : 0 ≤ z) (jp : 0 < j) (cert : y^i ≤ z^j) (ht : t ≤ (i:ℝ)/j) :
    y^t ≤ z := by
  refine (Real.rpow_le_rpow_of_exponent_le yp' ht).trans ?_
  apply (pow_le_pow_iff_left₀ (by positivity) zp jp.ne').mp
  rw [← Real.rpow_mul_natCast yp,div_mul_cancel₀ _ (by positivity),Real.rpow_natCast]
  exact cert

theorem avmParams {l u r s : ℝ} (ha : 0 < a)
    (rp : 0 ≤ r) (ll : l ≤ (2:ℝ)^(2*a)) (rl : r ≤ (3:ℝ)^(2*a))
    (uu : (2:ℝ)^(2*a) ≤ u) (su : (3:ℝ)^(2*a) ≤ s)
    (test : B ≤ ((1+l)/2)*((2+r)/3)) (rt : (2-1/u)*(2-1/s) ≤ R) :
    B ≤ ahB 6 a ∧ (∑ e ∈ (6:ℕ).divisors, anRate e a) ≤ R := by
  rw [avmSix ha,avmR ha]
  have two := Real.one_le_rpow (by norm_num : (1:ℝ) ≤ 2) (show 0 ≤ 2*a by positivity)
  have three := Real.one_le_rpow (by norm_num : (1:ℝ) ≤ 3) (show 0 ≤ 2*a by positivity)
  have t2 := one_div_le_one_div_of_le zero_lt_one two
  have t3 := one_div_le_one_div_of_le zero_lt_one three
  have h := sub_le_sub_left (one_div_le_one_div_of_le (zero_lt_one.trans_le two) uu) 2
  refine ⟨test.trans (mul_le_mul (by linarith) (by linarith) (by positivity) (by positivity)), ?_⟩
  exact (mul_le_mul h (sub_le_sub_left (one_div_le_one_div_of_le (zero_lt_one.trans_le three) su) 2)
    (by linarith only [t3]) (by linarith only [h,t2])).trans rt

#print axioms avmRow
#print axioms avmCap
#print axioms avmParams

end Pairing.Work.Growth
