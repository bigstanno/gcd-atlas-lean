import AMBand
import AMEarly
noncomputable section
namespace Pairing.Work.Growth
open Finset
set_option maxHeartbeats 2500000
variable {a b : ℝ} {n d q : ℕ}

theorem amLow {K : Finset ℕ} (size : 10^11 ≤ n) (card : n.divisors.card ≤ 8)
    (lo : 1/2048 ≤ a) (up : a ≤ 3/8) (ks : K ⊆ Icc 1 (n-1)) (one : 1 ∈ K) :
    ahDom n a K := by
  rcases le_total a (1/4) with t|t
  · exact ahDomOfCondition (by omega) card (by linarith) (by linarith)
      (amEarly size lo t) ks one
  rcases le_total a (1/3) with s|s
  · refine amBand (u:=1/4) (v:=89/100) (c:=1/5) (m:=1) (r:=3)
      (k:=17576) (w:=26) (z:=160) (y:=4500) size card
      ?_ t ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ks one
    all_goals norm_num
    linarith
  rcases le_total a (4/11) with v|v
  · refine amBand (u:=1/3) (v:=3/4) (c:=43/100) (m:=3) (r:=11)
      (k:=10000) (w:=12) (z:=80) (y:=1000) size card
      ?_ s ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ks one
    all_goals norm_num
    linarith
  · refine amBand (u:=4/11) (v:=33/49) (c:=54/100) (m:=1) (r:=4)
      (k:=6561) (w:=9) (z:=60) (y:=560) size card
      ?_ v ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ks one
    all_goals norm_num
    linarith
#print axioms amLow
end Pairing.Work.Growth
