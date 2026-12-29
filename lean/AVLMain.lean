import AVLNear
import AVLBand
noncomputable section
namespace Pairing.Work.Growth
open Finset Board
set_option maxHeartbeats 5000000
variable {q : ℕ} {a : ℝ}

/-- The remaining interval from the improved covariance cutoff up to one quarter.
The fifteen calls below come from AVLGenerate.py. -/
theorem avlQuarter (hq : q.Prime) (big : 1583 ≤ q) (sz : 150000 ≤ 6*q)
    (upper : 6*q ≤ 5000000) (lo : 1/128 ≤ a) (hi : a ≤ 1/4) :
    1 < nScore a (6*q) := by
  have hn : 4 ≤ 6*q := by omega
  have ha : 0 < a := by linarith
  have rate : (∑ e ∈ (6*q).divisors, anRate e a)+(1-2*a) ≤ 19/4 := by
    linarith only [avlRates hq big ha hi,ha]
  have base := ahBOne hn ha
  rcases le_total a (1/96) with t|l1
  · have power : ((6*q:ℕ):ℝ)^(2*a) ≤ 8/5 :=
      aqPower hn (by omega) 48 (by decide) (by norm_num) (by norm_num) (by push_cast; linarith)
    have rate1 : (∑ e ∈ (6*q).divisors, anRate e a)+(1-2*a) ≤ 13/5 := by
      linarith only [aqRate hn ha,power,ha]
    refine avlBand (F:=21/10) (z:=117018) sz upper ha hi lo ?_ rate1 ?_ base ?_
      48 985 1 ?_ ?_ ?_ ?_ ?_ 47 48 ?_ ?_ ?_ ?_ ?_
    all_goals norm_num
    all_goals linarith only [t]
  rcases le_total a (1/64) with t|l2
  · have power : ((6*q:ℕ):ℝ)^(2*a) ≤ 2 :=
      aqPower hn (by omega) 32 (by decide) (by norm_num) (by norm_num) (by push_cast; linarith)
    have rate2 : (∑ e ∈ (6*q).divisors, anRate e a)+(1-2*a) ≤ 3 := by
      linarith only [aqRate hn ha,power,ha]
    refine avlBand (F:=5/2) (z:=103356) sz upper ha hi l1 ?_ rate2 ?_ base ?_
      32 978 1 ?_ ?_ ?_ ?_ ?_ 31 32 ?_ ?_ ?_ ?_ ?_
    all_goals norm_num
    all_goals linarith only [t]
  rcases le_total a (1/48) with t|l3
  · refine avlBand (F:=14/5) (z:=91289) sz upper ha hi l2 ?_ rate ?_ base ?_
      24 971 1 ?_ ?_ ?_ ?_ ?_ 23 24 ?_ ?_ ?_ ?_ ?_
    all_goals norm_num
    all_goals linarith only [t]
  rcases le_total a (1/32) with t|l4
  · refine avlBand (F:=33/10) (z:=71217) sz upper ha hi l3 ?_ rate ?_ base ?_
      16 957 2 ?_ ?_ ?_ ?_ ?_ 15 16 ?_ ?_ ?_ ?_ ?_
    all_goals norm_num
    all_goals linarith only [t]
  rcases le_total a (1/24) with t|l5
  · refine avlBand (F:=37/10) (z:=55558) sz upper ha hi l4 ?_ rate ?_ base ?_
      12 943 2 ?_ ?_ ?_ ?_ ?_ 11 12 ?_ ?_ ?_ ?_ ?_
    all_goals norm_num
    all_goals linarith only [t]
  rcases le_total a (1/16) with t|l6
  · refine avlBand (F:=9/2) (z:=33812) sz upper ha hi l5 ?_ rate ?_ base ?_
      8 917 2 ?_ ?_ ?_ ?_ ?_ 7 8 ?_ ?_ ?_ ?_ ?_
    all_goals norm_num
    all_goals linarith only [t]
  rcases le_total a (1/12) with t|l7
  · refine avlBand (F:=53/10) (z:=20578) sz upper ha hi l6 ?_ rate ?_ base ?_
      6 890 2 ?_ ?_ ?_ ?_ ?_ 5 6 ?_ ?_ ?_ ?_ ?_
    all_goals norm_num
    all_goals linarith only [t]
  rcases le_total a (1/8) with t|l8
  · refine avlBand (F:=33/5) (z:=7621) sz upper ha hi l7 ?_ rate ?_ base ?_
      4 840 3 ?_ ?_ ?_ ?_ ?_ 3 4 ?_ ?_ ?_ ?_ ?_
    all_goals norm_num
    all_goals linarith only [t]
  rcases le_total a (1/6) with t|l9
  · refine avlBand (F:=39/5) (z:=2823) sz upper ha hi l8 ?_ rate ?_ base ?_
      3 793 3 ?_ ?_ ?_ ?_ ?_ 2 3 ?_ ?_ ?_ ?_ ?_
    all_goals norm_num
    all_goals linarith only [t]
  rcases le_total a (3/16) with t|l10
  · refine avlBand (F:=49/5) (z:=1718) sz upper ha hi l9 ?_ rate ?_ base ?_
      2 707 3 ?_ ?_ ?_ ?_ ?_ 5 8 ?_ ?_ ?_ ?_ ?_
    all_goals norm_num
    all_goals linarith only [t]
  rcases le_total a (1/5) with t|l11
  · refine avlBand (F:=49/5) (z:=1275) sz upper ha hi l10 ?_ rate ?_ base ?_
      2 707 3 ?_ ?_ ?_ ?_ ?_ 3 5 ?_ ?_ ?_ ?_ ?_
    all_goals norm_num
    all_goals linarith only [t]
  rcases le_total a (2/9) with t|l12
  · have start : 1/5 ≤ a := by linarith only [l11]
    have rateHi : (∑ e ∈ (6*q).divisors, anRate e a)+(1-2*a) ≤ 22/5 := by
      linarith only [avlRates hq big ha hi,start]
    have baseHi := avlBase hq big start
    refine avlBand (F:=49/5) (z:=750) sz upper ha hi l11 ?_ rateHi ?_ baseHi ?_
      2 707 3 ?_ ?_ ?_ ?_ ?_ 5 9 ?_ ?_ ?_ ?_ ?_
    all_goals norm_num
    all_goals linarith only [t]
  rcases le_total a (7/30) with t|l13
  · have start : 1/5 ≤ a := by linarith only [l12]
    have rateHi : (∑ e ∈ (6*q).divisors, anRate e a)+(1-2*a) ≤ 22/5 := by
      linarith only [avlRates hq big ha hi,start]
    have baseHi := avlBase hq big start
    refine avlBand (F:=49/5) (z:=576) sz upper ha hi l12 ?_ rateHi ?_ baseHi ?_
      2 707 3 ?_ ?_ ?_ ?_ ?_ 8 15 ?_ ?_ ?_ ?_ ?_
    all_goals norm_num
    all_goals linarith only [t]
  rcases le_total a (6/25) with t|l14
  · have start : 1/5 ≤ a := by linarith only [l13]
    have rateHi : (∑ e ∈ (6*q).divisors, anRate e a)+(1-2*a) ≤ 22/5 := by
      linarith only [avlRates hq big ha hi,start]
    have baseHi := avlBase hq big start
    refine avlBand (F:=49/5) (z:=491) sz upper ha hi l13 ?_ rateHi ?_ baseHi ?_
      2 707 3 ?_ ?_ ?_ ?_ ?_ 13 25 ?_ ?_ ?_ ?_ ?_
    all_goals norm_num
    all_goals linarith only [t]
  · have start : 1/5 ≤ a := by linarith only [l14]
    have rateHi : (∑ e ∈ (6*q).divisors, anRate e a)+(1-2*a) ≤ 22/5 := by
      linarith only [avlRates hq big ha hi,start]
    have baseHi := avlBase hq big start
    refine avlBand (F:=49/5) (z:=387) sz upper ha hi l14 ?_ rateHi ?_ baseHi ?_
      2 707 3 ?_ ?_ ?_ ?_ ?_ 1 2 ?_ ?_ ?_ ?_ ?_
    all_goals norm_num
    all_goals linarith only [hi]

/-- Full lower band for p=3 under the finite size hypotheses. -/
theorem avlLow (hq : q.Prime) (big : 1583 ≤ q) (sz : 150000 ≤ 6*q)
    (upper : 6*q ≤ 5000000) (ha : 0 < a) (hi : a ≤ 1/4) :
    1 < nScore a (2*(3*q)) := by
  rcases le_total a (1/128) with h|h
  · exact avlNear Nat.prime_three hq le_rfl (by omega) (by omega) (by omega) (by omega) ha h
  · rw [← mul_assoc]
    exact avlQuarter hq big sz upper h hi

#print axioms avlQuarter
#print axioms avlLow
end Pairing.Work.Growth
