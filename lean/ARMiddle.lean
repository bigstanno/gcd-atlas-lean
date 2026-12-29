import ARFirst
noncomputable section
namespace Pairing.Work.Growth
open Finset
set_option maxHeartbeats 2100000
variable {n d e r g : ℕ} {a : ℝ}

open Board
variable {u v w y : ℝ} {p q m : ℕ}
theorem arBand (hp : p.Prime) (hq : q.Prime) (pg : 3 ≤ p) (le : p ≤ q)
    (size : 10^8 ≤ 2*(p*q)) (lo : 3/8 ≤ a) (hi : a ≤ 2/5)
    (up : 0 < u) (ul : u ≤ a) (ru : v ≤ 1)
    (slope : 1-2*u ≤ v*(1-u)^2) (gap : v^2 ≤ (999/1000)*w^2)
    (mp : 0 < m) (rr : 0 < r) (ht : (m:ℝ)/r ≤ 1-2*a)
    (yp : 0 < y) (yk : y^r ≤ (700:ℝ)^m)
    (win : (1+1/((m:ℝ)/r*y))*w^2 < (88/100:ℝ)^2) : 1 < nScore a (2*(p*q)) := by
  have ap : 0 < a := by linarith
  have au : 2*a < 1 := by linarith
  have zone := (apWide hp hq pg le lo hi).1
  have cu : 1-w^2 ≤ 1 := by linarith [sq_nonneg w]
  have lead := amLead (by omega : 4 ≤ 2*(p*q)) ap au
    (amGap (by omega) au up.le ul ru cu slope (by linarith only [gap]))
  have tp : 0 < (m:ℝ)/r := by positivity
  have tail : 1 / ((1-2*a)*((700:ℕ):ℝ)^(1-2*a)) ≤ 1 / ((m:ℝ)/r*y) :=
    one_div_le_one_div_of_le (mul_pos tp yp)
      (mul_le_mul ht (amRoot (by norm_num) yp.le m r rr (by push_cast; exact yk) ht)
        yp.le (tp.le.trans ht))
  exact arMiddleScore (by omega) ap au lead (arFirst hp hq pg le size lo hi) cu
    (by decide : 1 ≤ 700) (by omega) (fun d hd _ => zone d hd (by omega)) tail
    (by linarith only [win])


theorem arMiddle (hp : p.Prime) (hq : q.Prime) (pg : 3 ≤ p) (le : p ≤ q)
    (size : 10^8 ≤ 2*(p*q)) (lo : 3/8 ≤ a) (hi : a ≤ 2/5) :
    1 < nScore a (2*(p*q)) := by
  rcases le_total a (16/42) with t|h1
  · refine arBand (u:=3/8) (v:=(1-2*(3/8))/(1-(3/8))^2) (w:=64033/100000)
      (m:=5) (r:=21) (y:=4757/1000)
      hp hq pg le size lo hi ?_ lo ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    all_goals norm_num
    linarith only [t]
  rcases le_total a (17/44) with t|h2
  · refine arBand (u:=16/42) (v:=(1-2*(16/42))/(1-(16/42))^2) (w:=62162/100000)
      (m:=5) (r:=22) (y:=4432/1000)
      hp hq pg le size lo hi ?_ h1 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    all_goals norm_num
    linarith only [t]
  rcases le_total a (18/46) with t|h3
  · refine arBand (u:=17/44) (v:=(1-2*(17/44))/(1-(17/44))^2) (w:=60387/100000)
      (m:=5) (r:=23) (y:=4154/1000)
      hp hq pg le size lo hi ?_ h2 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    all_goals norm_num
    linarith only [t]
  rcases le_total a (23/58) with t|h4
  · refine arBand (u:=18/46) (v:=(1-2*(18/46))/(1-(18/46))^2) (w:=58703/100000)
      (m:=6) (r:=29) (y:=3878/1000)
      hp hq pg le size lo hi ?_ h3 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    all_goals norm_num
    linarith only [t]
  · refine arBand (u:=23/58) (v:=(1-2*(23/58))/(1-(23/58))^2) (w:=56845/100000)
      (m:=1) (r:=5) (y:=3706/1000)
      hp hq pg le size lo hi ?_ h4 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    all_goals norm_num
    linarith only [hi]

#print axioms arMiddle
end Pairing.Work.Growth
