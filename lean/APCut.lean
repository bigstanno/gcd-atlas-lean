import APBand
noncomputable section
namespace Pairing.Work.Growth
open Finset
set_option exponentiation.threshold 500
set_option maxHeartbeats 2100000
variable {n d e r g : ℕ} {a : ℝ}

variable {p q : ℕ}
theorem apThird (hp : p.Prime) (hq : q.Prime) (lo : 1/3 ≤ a) : 129/100 ≤ ahB (2*(p*q)) a := by
  have ap : 0 < a := by linarith
  have np := Nat.mul_pos Nat.prime_two.pos (Nat.mul_pos hp.pos hq.pos)
  have sub : (2:ℕ).divisors ⊆ (2*(p*q)).divisors := by
    intro e he
    exact Nat.mem_divisors.mpr ⟨(Nat.mem_divisors.mp he).1.trans (dvd_mul_right _ _),np.ne'⟩
  have b := sum_le_sum_of_subset_of_nonneg (f:=fun e => afJ a e / (e:ℝ)) sub
    (fun e he _ => div_nonneg (afJPos ap (Nat.pos_of_mem_divisors he)).le (Nat.cast_nonneg _))
  have one : afJ a 1 = 1 := by simpa using afJSum ap (by decide : 0 < 1)
  have t := afJSum ap Nat.prime_two.pos
  rw [Nat.Prime.divisors Nat.prime_two,sum_insert (by decide),sum_singleton,one] at b t
  have lower : 79/50 ≤ (2:ℝ)^(2*a) := by
    refine le_trans ?_ (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2)
      (show 2/3 ≤ 2*a by linarith))
    apply (pow_le_pow_iff_left₀ (by norm_num : (0:ℝ) ≤ 79/50)
      (by positivity : 0 ≤ (2:ℝ)^(2/3:ℝ)) (by decide : (3:ℕ)≠0)).mp
    rw [← Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2)]
    norm_num
  refine le_trans ?_ b
  push_cast at t ⊢
  linarith only [t,lower]

theorem apNear (hp : p.Prime) (hq : q.Prime) (lo : 37/100 ≤ a) : 4/3 ≤ ahB (2*(p*q)) a := by
  have ap : 0 < a := by linarith
  have np := Nat.mul_pos Nat.prime_two.pos (Nat.mul_pos hp.pos hq.pos)
  have sub : (2:ℕ).divisors ⊆ (2*(p*q)).divisors := by
    intro e he
    exact Nat.mem_divisors.mpr ⟨(Nat.mem_divisors.mp he).1.trans (dvd_mul_right _ _),np.ne'⟩
  have b := sum_le_sum_of_subset_of_nonneg (f:=fun e => afJ a e / (e:ℝ)) sub
    (fun e he _ => div_nonneg (afJPos ap (Nat.pos_of_mem_divisors he)).le (Nat.cast_nonneg _))
  have one : afJ a 1 = 1 := by simpa using afJSum ap (by decide : 0 < 1)
  have t := afJSum ap Nat.prime_two.pos
  rw [Nat.Prime.divisors Nat.prime_two,sum_insert (by decide),sum_singleton,one] at b t
  have lower : 5/3 ≤ (2:ℝ)^(2*a) := by
    refine le_trans ?_ (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2)
      (show 37/50 ≤ 2*a by linarith))
    apply (pow_le_pow_iff_left₀ (by norm_num : (0:ℝ) ≤ 5/3)
      (by positivity : 0 ≤ (2:ℝ)^(37/50:ℝ)) (by decide : (50:ℕ)≠0)).mp
    rw [← Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2)]
    norm_num
  refine le_trans ?_ b
  push_cast at t ⊢
  linarith only [t,lower]


theorem apCut (hp : p.Prime) (hq : q.Prime) (pg : 3 ≤ p) (le : p ≤ q) (hd : 1 ≤ d)
    (large : 24000*d ≤ 2*(p*q)) (lo : 1/4 ≤ a) (hi : a ≤ 3/8) :
    0 < anGain (2*(p*q)) ((2*(p*q)-1)/d) 1 d a := by
  have hn : 3000 ≤ 2*(p*q) := by omega
  have rates := anRateSum hp hq pg le lo hi
  have base := anBase hp hq pg le lo hi
  rcases le_total a (8/26) with t|h1
  · refine aoThinBand (u:=1/4) (v:=(1-2*(1/4))/(1-(1/4))^2)
      (m:=5) (r:=13) (z:=48383/1000) (w:=88934/100000)
      hd hn (by decide : 1 ≤ 24000) large rates (by norm_num : (0:ℝ) ≤ 6/5) base
      ?_ lo ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    all_goals norm_num
    linarith only [t]
  rcases le_total a (21/62) with t|h2
  · refine aoThinBand (u:=8/26) (v:=(1-2*(8/26))/(1-(8/26))^2)
      (m:=10) (r:=31) (z:=25880/1000) (w:=80288/100000)
      hd hn (by decide : 1 ≤ 24000) large rates (by norm_num : (0:ℝ) ≤ 6/5) base
      ?_ h1 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    all_goals norm_num
    linarith only [t]
  have mid := apThird hp hq (by linarith only [h2] : 1/3 ≤ a)
  rcases le_total a (5/14) with t|h3
  · refine aoThinBand (u:=21/62) (v:=(1-2*(21/62))/(1-(21/62))^2)
      (m:=2) (r:=7) (z:=17843/1000) (w:=73803/100000)
      hd hn (by decide : 1 ≤ 24000) large rates (by norm_num : (0:ℝ) ≤ 129/100) mid
      ?_ h2 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    all_goals norm_num
    linarith only [t]
  rcases le_total a (19/52) with t|h4
  · refine aoThinBand (u:=5/14) (v:=(1-2*(5/14))/(1-(5/14))^2)
      (m:=7) (r:=26) (z:=15110/1000) (w:=69171/100000)
      hd hn (by decide : 1 ≤ 24000) large rates (by norm_num : (0:ℝ) ≤ 129/100) mid
      ?_ h3 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    all_goals norm_num
    linarith only [t]
  rcases le_total a (48/130) with t|h5
  · refine aoThinBand (u:=19/52) (v:=(1-2*(19/52))/(1-(19/52))^2)
      (m:=17) (r:=65) (z:=13982/1000) (w:=66884/100000)
      hd hn (by decide : 1 ≤ 24000) large rates (by norm_num : (0:ℝ) ≤ 129/100) mid
      ?_ h4 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    all_goals norm_num
    linarith only [t]
  rcases le_total a (49/132) with t|h6
  · refine aoThinBand (u:=48/130) (v:=(1-2*(48/130))/(1-(48/130))^2)
      (m:=17) (r:=66) (z:=13434/1000) (w:=65768/100000)
      hd hn (by decide : 1 ≤ 24000) large rates (by norm_num : (0:ℝ) ≤ 129/100) mid
      ?_ h5 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    all_goals norm_num
    linarith only [t]
  have last := apNear hp hq (by linarith only [h6] : 37/100 ≤ a)
  rcases le_total a (65/174) with t|h7
  · refine aoThinBand (u:=49/132) (v:=(1-2*(49/132))/(1-(49/132))^2)
      (m:=22) (r:=87) (z:=12812/1000) (w:=65180/100000)
      hd hn (by decide : 1 ≤ 24000) large rates (by norm_num : (0:ℝ) ≤ 4/3) last
      ?_ h6 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    all_goals norm_num
    linarith only [t]
  rcases le_total a (206/550) with t|h8
  · refine aoThinBand (u:=65/174) (v:=(1-2*(65/174))/(1-(65/174))^2)
      (m:=69) (r:=275) (z:=12561/1000) (w:=64472/100000)
      hd hn (by decide : 1 ≤ 24000) large rates (by norm_num : (0:ℝ) ≤ 4/3) last
      ?_ h7 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    all_goals norm_num
    linarith only [t]
  · refine aoThinBand (u:=206/550) (v:=(1-2*(206/550))/(1-(206/550))^2)
      (m:=1) (r:=4) (z:=12446/1000) (w:=64172/100000)
      hd hn (by decide : 1 ≤ 24000) large rates (by norm_num : (0:ℝ) ≤ 4/3) last
      ?_ h8 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    all_goals norm_num
    linarith only [hi]

theorem apShortOfGain (hn : 4 ≤ n) (hd : 1 ≤ d) (ap : 0 < a)
    (bad : afPart (n-1) a d ≤ 0) : anGain n ((n-1)/d) 1 d a ≤ 0 := by
  apply le_trans (anCompare ap hd le_rfl (Nat.gcd_pos_of_pos_left n hd) (one_dvd _))
  apply nonpos_of_mul_nonpos_right _ (show 0 < anRate d a from
    div_pos (afJPos ap hd) (by positivity))
  rw [← anExact hn hd]
  exact mul_nonpos_of_nonneg_of_nonpos (by positivity) bad

theorem apShort (hp : p.Prime) (hq : q.Prime) (pg : 3 ≤ p) (le : p ≤ q) (hd : 1 ≤ d)
    (lo : 1/4 ≤ a) (hi : a ≤ 3/8) (bad : afPart (2*(p*q)-1) a d ≤ 0) :
    (2*(p*q)-1)/d < 24000 := by
  rw [Nat.div_lt_iff_lt_mul hd]
  apply lt_of_le_of_lt (Nat.sub_le _ _) (lt_of_not_ge ?_)
  intro h
  exact (apShortOfGain (by omega) hd (by linarith) bad).not_gt (apCut hp hq pg le hd h lo hi)

theorem apWideShort (hp : p.Prime) (hq : q.Prime) (pg : 3 ≤ p) (le : p ≤ q) (hd : 1 ≤ d)
    (lo : 3/8 ≤ a) (hi : a ≤ 2/5) (bad : afPart (2*(p*q)-1) a d ≤ 0) :
    (2*(p*q)-1)/d < 142850 := by
  rw [Nat.div_lt_iff_lt_mul hd]
  apply lt_of_le_of_lt (Nat.sub_le _ _) (lt_of_not_ge ?_)
  intro h
  exact (apShortOfGain (by omega) hd (by linarith) bad).not_gt
    ((apWide hp hq pg le lo hi).1 d hd h)

#print axioms apShort
#print axioms apWideShort
end Pairing.Work.Growth
