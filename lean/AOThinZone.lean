import AOThinBand
noncomputable section
namespace Pairing.Work.Growth
open Finset
set_option maxHeartbeats 2100000
variable {p q d : ℕ} {a : ℝ}

/-- Even the g=1 lower estimate is positive, including when gcd(d,n)>1. -/
theorem aoThinZone (hp : p.Prime) (hq : q.Prime) (pg : 3 ≤ p) (le : p ≤ q) (hd : 1 ≤ d)
    (large : 40000*d ≤ 2*(p*q)) (lo : 1/4 ≤ a) (hi : a ≤ 3/8) :
    0 < anGain (2*(p*q)) ((2*(p*q)-1)/d) 1 d a := by
  have hn : 3000 ≤ 2*(p*q) := by omega
  have rates := anRateSum hp hq pg le lo hi
  have base := anBase hp hq pg le lo hi
  rcases le_total a (5/16) with t|h1
  · refine aoThinBand (u:=1/4) (v:=(1-2*(1/4))/(1-(1/4))^2)
      (m:=3) (r:=8) (z:=53) (w:=9/10) hd hn (by decide : 1 ≤ 40000) large rates
      (by norm_num : (0:ℝ) ≤ 6/5) base ?_ lo
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    all_goals norm_num
    linarith only [t]
  rcases le_total a (11/32) with t|h2
  · refine aoThinBand (u:=5/16) (v:=(1-2*(5/16))/(1-(5/16))^2)
      (m:=5) (r:=16) (z:=27) (w:=4/5) hd hn (by decide : 1 ≤ 40000) large rates
      (by norm_num : (0:ℝ) ≤ 6/5) base ?_ h1
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    all_goals norm_num
    linarith only [t]
  rcases le_total a (13/36) with t|h3
  · refine aoThinBand (u:=11/32) (v:=(1-2*(11/32))/(1-(11/32))^2)
      (m:=5) (r:=18) (z:=189/10) (w:=73/100) hd hn (by decide : 1 ≤ 40000) large rates
      (by norm_num : (0:ℝ) ≤ 6/5) base ?_ h2
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    all_goals norm_num
    linarith only [t]
  rcases le_total a (7/19) with t|h4
  · refine aoThinBand (u:=13/36) (v:=(1-2*(13/36))/(1-(13/36))^2)
      (m:=5) (r:=19) (z:=16) (w:=69/100) hd hn (by decide : 1 ≤ 40000) large rates
      (by norm_num : (0:ℝ) ≤ 6/5) base ?_ h3
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    all_goals norm_num
    linarith only [t]
  rcases le_total a (29/78) with t|h5
  · refine aoThinBand (u:=7/19) (v:=(1-2*(7/19))/(1-(7/19))^2)
      (m:=10) (r:=39) (z:=151/10) (w:=67/100) hd hn (by decide : 1 ≤ 40000) large rates
      (by norm_num : (0:ℝ) ≤ 6/5) base ?_ h4
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    all_goals norm_num
    linarith only [t]
  · refine aoThinBand (u:=29/78) (v:=(1-2*(29/78))/(1-(29/78))^2)
      (m:=1) (r:=4) (z:=707/50) (w:=6505/10000) hd hn (by decide : 1 ≤ 40000) large rates
      (by norm_num : (0:ℝ) ≤ 6/5) base ?_ h5
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    all_goals norm_num
    linarith only [hi]

theorem aoThinShort (hp : p.Prime) (hq : q.Prime) (pg : 3 ≤ p) (le : p ≤ q) (hd : 1 ≤ d)
    (lo : 1/4 ≤ a) (hi : a ≤ 3/8) (bad : anGain (2*(p*q)) ((2*(p*q)-1)/d) 1 d a ≤ 0) :
    (2*(p*q)-1)/d < 40000 := by
  rw [Nat.div_lt_iff_lt_mul hd]
  exact lt_of_le_of_lt (Nat.sub_le _ _) (lt_of_not_ge fun h =>
    bad.not_gt (aoThinZone hp hq pg le hd h lo hi))

#print axioms aoThinZone
#print axioms aoThinShort
end Pairing.Work.Growth
