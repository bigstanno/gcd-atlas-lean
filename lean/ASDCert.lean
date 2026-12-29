import ASDEnvelope
noncomputable section
namespace Pairing.Work.Growth
open Finset
set_option maxHeartbeats 2200000
variable {p q d : ℕ} {a : ℝ}

/-- For a band ending at 2a = u/r, offset x below the endpoint,
certify both radical bounds by integer powers. The final inequality
is polynomial after clearing the denominator of asdWeight. -/
theorem asdCert {x y R z : ℝ} {L u r : ℕ}
    (hp : p.Prime) (hq : q.Prime) (pg : 3 ≤ p) (le : p ≤ q)
    (hd : 1 ≤ d) (ll : 6561 ≤ L) (large : L*d ≤ 2*(p*q))
    (lo : 1/4 ≤ a) (hi : 2*a < 1) (xp : 0 ≤ x) (xu : x ≤ 1/4)
    (rp : 0 < r) (hr : (2*a+x)*(r:ℝ) = u) (ht : (1:ℝ)/r ≤ 1-2*a-x)
    (yp : 0 ≤ y) (yl : y^r ≤ (2:ℝ)^u) (ru : R ≤ 1)
    (rc : (1-R)^r*(2:ℝ)^u ≤ 1) (zp : 0 ≤ z) (zk : z^r ≤ L)
    (win : (1+3*asdWeight a)*(1+R)+(1-2*a) <
      (1-asdWeight a)*((1+y*(1-(7/10)*x))/2)*(z*(1+2*x)^4)) :
    0 < anGain (2*(p*q)) ((2*(p*q)-1)/d) 1 d a := by
  have ap : 0 < a := by linarith
  have hrp : ((2:ℝ)^(2*a+x))^r = (2:ℝ)^u := by
    rw [← Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2),hr,Real.rpow_natCast]
  have hlow : y ≤ (2:ℝ)^(2*a+x) := by
    apply (pow_le_pow_iff_left₀ yp (by positivity : 0 ≤ (2:ℝ)^(2*a+x)) rp.ne').mp
    rwa [hrp]
  have rt : (1-R)*(2:ℝ)^(2*a) ≤ 1 := by
    refine le_trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le
      (by norm_num : (1:ℝ) ≤ 2) (le_add_of_nonneg_right xp)) (sub_nonneg.mpr ru)) ?_
    apply (pow_le_pow_iff_left₀ (mul_nonneg (sub_nonneg.mpr ru)
      (by positivity : 0 ≤ (2:ℝ)^(2*a+x))) zero_le_one rp.ne').mp
    rwa [mul_pow,hrp,one_pow]
  have dp : (0:ℝ) < d := by exact_mod_cast hd
  have big : (L:ℝ) ≤ ((2*(p*q):ℕ):ℝ)/d := by
    rw [le_div_iff₀ dp]
    exact_mod_cast large
  have sz : (6561:ℝ) ≤ L := by exact_mod_cast ll
  have b : 3000 ≤ 2*(p*q) :=
    (show 3000 ≤ L by omega).trans ((Nat.le_mul_of_pos_right L hd).trans large)
  have bp : 0 ≤ (1+y*(1-(7/10)*x))/2 :=
    div_nonneg (add_nonneg zero_le_one (mul_nonneg yp (by linarith only [xu]))) (by norm_num)
  refine asdGain hp hq pg le hd b ap hi (asdWeightLe lo hi) rt bp
    (asdBase ap xp xu hlow) (asdPower (sz.trans big) xp ?_) win
  exact amRoot ((show (1:ℝ) ≤ L by linarith).trans big) zp 1 r rp
    (by rw [pow_one]; exact zk.trans big) (by simpa using ht)

#print axioms asdCert
end Pairing.Work.Growth
