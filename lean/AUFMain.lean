import AUFBound
noncomputable section
namespace Pairing.Work.Growth
open Finset Board Filter
open scoped Topology
set_option maxHeartbeats 3000000
variable {m n i j q : ℕ} {a : ℝ}

/-- The retained fraction tends to zero, whether measured against the
independent baseline or against the full observed triangle mass. -/
theorem aufVanish (ha : 0 ≤ a) (small : a < 1/6) :
    Tendsto (fun q : ℕ => aufRetained q a / atNull (6*q) a) atTop (𝓝 0) ∧
    Tendsto (fun q : ℕ => aufRetained q a / atObs (6*q) a) atTop (𝓝 0) := by
  have grow : Tendsto (fun q : ℕ => (↑(6*q:ℕ):ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp
      (tendsto_atTop_mono (f:=id) (fun q => (show q ≤ 6*q by omega)) tendsto_id)
  have lim : Tendsto (fun q : ℕ => 20*(↑(6*q:ℕ):ℝ)^(6*a-1)) atTop (𝓝 0) := by
    have h := ((tendsto_rpow_neg_atTop (by linarith : 0 < 1-6*a)).comp grow).const_mul 20
    simpa only [mul_zero,Function.comp_def,neg_sub] using h
  have pos : ∀ᶠ q : ℕ in atTop, 0 < q := eventually_ge_atTop 1
  constructor
  · exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds lim
      (pos.mono fun _ h => (aufBound h ha).1.1)
      (pos.mono fun _ h => (aufBound h ha).1.2)
  · exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds lim
      (pos.mono fun _ h => (aufBound h ha).2.1)
      (pos.mono fun _ h => (aufBound h ha).2.2)

/-- This truncation cannot win at any exponent up to a tenth, already
from q = 299. No primality is required. -/
theorem aufLose (hq : 299 ≤ q) (ha : 0 ≤ a) (hi : a ≤ 1/10) :
    aufRetained q a / atNull (6*q) a < 1 := by
  let n := (↑(6*q:ℕ):ℝ)
  have ng : (1794:ℝ) ≤ n := by
    unfold n
    exact_mod_cast (show 1794 ≤ 6*q by omega)
  have np : 0 < n := by linarith
  have k : 20 < n^(2/5:ℝ) := by
    apply (pow_lt_pow_iff_left₀ (by norm_num : (0:ℝ) ≤ 20)
      (by positivity : 0 ≤ n^(2/5:ℝ)) (by decide : (5:ℕ) ≠ 0)).mp
    rw [← Real.rpow_mul_natCast np.le,show (2/5:ℝ)*(↑(5:ℕ):ℝ) = 2 by norm_num,
      Real.rpow_two]
    exact (show (20:ℝ)^5 < (1794:ℝ)^2 by norm_num).trans_le
      (pow_le_pow_left₀ (by norm_num) ng 2)
  refine (aufBound (show 0 < q by omega) ha).1.2.trans_lt ?_
  change 20*n^(6*a-1) < 1
  refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le
    (by linarith : 1 ≤ n) (by linarith : 6*a-1 ≤ -(2/5))) (by norm_num)) ?_
  rw [Real.rpow_neg np.le,← div_eq_mul_inv,div_lt_one (by positivity)]
  exact k

theorem auf1583 (hq : q = 1583) :
    aufRetained q (1/10) / atNull (6*q) (1/10) < 1 :=
  aufLose (q:=q) (a:=1/10) (by omega) (by norm_num) le_rfl

#print axioms aufVanish
#print axioms aufLose
#print axioms auf1583
end Pairing.Work.Growth
