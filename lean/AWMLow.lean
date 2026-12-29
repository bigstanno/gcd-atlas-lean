import AVLNear
import AWMBand
noncomputable section
namespace Pairing.Work.Growth
open Finset Board Filter
open scoped Topology
set_option maxHeartbeats 6000000
variable {m n p q : ℕ} {a : ℝ}

/-- All fifteen rational certificates have the same rate bound and use B ≥ 1. -/
theorem awmLow (hp : p.Prime) (hq : q.Prime) (pg : 3 ≤ p) (le : p ≤ q)
    (big : 256 ≤ q) (sz : 500000 ≤ 2*(p*q)) (up : 2*(p*q) ≤ 5000000)
    (ha : 0 < a) (hi : a ≤ 1/4) : 1 < nScore a (2*(p*q)) := by
  rcases le_total a (1/128) with h|lo
  · exact avlNear hp hq pg le big (by omega) up ha h
  have rate := awmRate hp hq pg le ha hi
  have base := ahBOne (show 4 ≤ 2*(p*q) by omega) ha
  rcases le_total a (1/96) with t|l1
  · refine awmBand (F:=21/10) (z:=380400) sz up ha hi lo ?_ rate ?_ base ?_
      48 985 1 ?_ ?_ ?_ ?_ ?_ 47 48 ?_ ?_ ?_ ?_ ?_
    all_goals norm_num
    all_goals linarith only [t]
  rcases le_total a (1/64) with t|l2
  · refine awmBand (F:=5/2) (z:=331800) sz up ha hi l1 ?_ rate ?_ base ?_
      32 978 1 ?_ ?_ ?_ ?_ ?_ 31 32 ?_ ?_ ?_ ?_ ?_
    all_goals norm_num
    all_goals linarith only [t]
  rcases le_total a (1/48) with t|l3
  · refine awmBand (F:=14/5) (z:=289409) sz up ha hi l2 ?_ rate ?_ base ?_
      24 971 1 ?_ ?_ ?_ ?_ ?_ 23 24 ?_ ?_ ?_ ?_ ?_
    all_goals norm_num
    all_goals linarith only [t]
  rcases le_total a (1/32) with t|l4
  · refine awmBand (F:=33/10) (z:=220183) sz up ha hi l3 ?_ rate ?_ base ?_
      16 957 2 ?_ ?_ ?_ ?_ ?_ 15 16 ?_ ?_ ?_ ?_ ?_
    all_goals norm_num
    all_goals linarith only [t]
  rcases le_total a (1/24) with t|l5
  · refine awmBand (F:=37/10) (z:=167515) sz up ha hi l4 ?_ rate ?_ base ?_
      12 943 2 ?_ ?_ ?_ ?_ ?_ 11 12 ?_ ?_ ?_ ?_ ?_
    all_goals norm_num
    all_goals linarith only [t]
  rcases le_total a (1/16) with t|l6
  · refine awmBand (F:=9/2) (z:=96961) sz up ha hi l5 ?_ rate ?_ base ?_
      8 917 2 ?_ ?_ ?_ ?_ ?_ 7 8 ?_ ?_ ?_ ?_ ?_
    all_goals norm_num
    all_goals linarith only [t]
  rcases le_total a (1/12) with t|l7
  · refine awmBand (F:=53/10) (z:=56123) sz up ha hi l6 ?_ rate ?_ base ?_
      6 890 2 ?_ ?_ ?_ ?_ ?_ 5 6 ?_ ?_ ?_ ?_ ?_
    all_goals norm_num
    all_goals linarith only [t]
  rcases le_total a (1/8) with t|l8
  · refine awmBand (F:=33/5) (z:=18803) sz up ha hi l7 ?_ rate ?_ base ?_
      4 840 3 ?_ ?_ ?_ ?_ ?_ 3 4 ?_ ?_ ?_ ?_ ?_
    all_goals norm_num
    all_goals linarith only [t]
  rcases le_total a (1/6) with t|l9
  · refine awmBand (F:=39/5) (z:=6299) sz up ha hi l8 ?_ rate ?_ base ?_
      3 793 3 ?_ ?_ ?_ ?_ ?_ 2 3 ?_ ?_ ?_ ?_ ?_
    all_goals norm_num
    all_goals linarith only [t]
  rcases le_total a (3/16) with t|l10
  · refine awmBand (F:=49/5) (z:=3646) sz up ha hi l9 ?_ rate ?_ base ?_
      2 707 3 ?_ ?_ ?_ ?_ ?_ 5 8 ?_ ?_ ?_ ?_ ?_
    all_goals norm_num
    all_goals linarith only [t]
  rcases le_total a (1/5) with t|l11
  · refine awmBand (F:=49/5) (z:=2626) sz up ha hi l10 ?_ rate ?_ base ?_
      2 707 3 ?_ ?_ ?_ ?_ ?_ 3 5 ?_ ?_ ?_ ?_ ?_
    all_goals norm_num
    all_goals linarith only [t]
  rcases le_total a (2/9) with t|l12
  · refine awmBand (F:=49/5) (z:=1465) sz up ha hi l11 ?_ rate ?_ base ?_
      2 707 3 ?_ ?_ ?_ ?_ ?_ 5 9 ?_ ?_ ?_ ?_ ?_
    all_goals norm_num
    all_goals linarith only [t]
  rcases le_total a (7/30) with t|l13
  · refine awmBand (F:=49/5) (z:=1095) sz up ha hi l12 ?_ rate ?_ base ?_
      2 707 3 ?_ ?_ ?_ ?_ ?_ 8 15 ?_ ?_ ?_ ?_ ?_
    all_goals norm_num
    all_goals linarith only [t]
  rcases le_total a (6/25) with t|l14
  · refine awmBand (F:=49/5) (z:=919) sz up ha hi l13 ?_ rate ?_ base ?_
      2 707 3 ?_ ?_ ?_ ?_ ?_ 13 25 ?_ ?_ ?_ ?_ ?_
    all_goals norm_num
    all_goals linarith only [t]
  · refine awmBand (F:=49/5) (z:=707) sz up ha hi l14 ?_ rate ?_ base ?_
      2 707 3 ?_ ?_ ?_ ?_ ?_ 1 2 ?_ ?_ ?_ ?_ ?_
    all_goals norm_num
    all_goals linarith only [hi]

#print axioms awmLow
end Pairing.Work.Growth
