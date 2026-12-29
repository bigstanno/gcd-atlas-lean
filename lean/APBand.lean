import APFirst
noncomputable section
namespace Pairing.Work.Growth
open Finset
set_option maxHeartbeats 2100000
variable {n d e r g : ℕ} {a : ℝ}

variable {u v w z y : ℝ} {m p q : ℕ} {K : Finset ℕ}

def apZone (n : ℕ) (a : ℝ) : Prop :=
  ∀ d, 1 ≤ d → 142850*d ≤ n → 0 < anGain n ((n-1)/d) 1 d a

def apJoint (n : ℕ) (a : ℝ) : Prop :=
  apZone n a ∧ (10^9 ≤ n → ∀ K : Finset ℕ, K ⊆ Icc 1 (n-1) → 1 ∈ K → aoWins n a K)

/-- Each row uses the same rate and centering certificates twice.
The zone bound applies at every size, the tail test only at large sizes. -/
theorem apBand (hp : p.Prime) (hq : q.Prime) (pg : 3 ≤ p) (le : p ≤ q)
    (lo : 3/8 ≤ a) (hi : a ≤ 2/5)
    (up : 0 < u) (ul : u ≤ a) (ru : v ≤ 1) (wp : 0 ≤ w) (wu : w ≤ 1)
    (slope : 1-2*u ≤ v*(1-u)^2) (gap : v^2 ≤ (999/1000)*w^2)
    (mp : 0 < m) (rr : 0 < r) (ht : (m:ℝ)/r ≤ 1-2*a)
    (zp : 0 < z) (zk : z^r ≤ (142850:ℝ)^m)
    (good : 6+(1-2*u) < (1-w)*(4/3)*z)
    (yp : 0 < y) (yk : y^r ≤ (7000:ℝ)^m)
    (win : (1+2*(1/((m:ℝ)/r*y)))*w^2 < (925/1000:ℝ)^2) : apJoint (2*(p*q)) a := by
  have ap : 0 < a := by linarith
  have au : 2*a < 1 := by linarith
  have zone : apZone (2*(p*q)) a := by
    intro d hd large
    exact aoThinBand hd (by omega) (by decide : 1 ≤ 142850) large
      (aoWideRateSum hp hq pg le ap (by linarith)) (by norm_num : (0:ℝ) ≤ 4/3)
      (aoWideBase hp hq lo) up ul ru wp wu slope gap mp rr ht zp zk good
  refine ⟨zone,?_⟩
  intro size K ks one
  have cu : 1-w^2 ≤ 1 := by linarith [sq_nonneg w]
  have lead := amLead (by omega : 4 ≤ 2*(p*q)) ap au
    (amGap (by omega) au up.le ul ru cu slope (by linarith only [gap]))
  have tp : 0 < (m:ℝ)/r := by positivity
  have tail : 1 / ((1-2*a)*((7000:ℕ):ℝ)^(1-2*a)) ≤ 1 / ((m:ℝ)/r*y) :=
    one_div_le_one_div_of_le (mul_pos tp yp)
      (mul_le_mul ht (amRoot (by norm_num) yp.le m r rr (by push_cast; exact yk) ht)
        yp.le (tp.le.trans ht))
  exact apDom (by omega) ap au lead (apFirst hp hq pg le size lo hi) cu
    (by decide : 1 ≤ 7000) (by omega) (fun d hd _ => zone d hd (by omega)) tail
    (by linarith only [win]) ks one

theorem apWide (hp : p.Prime) (hq : q.Prime) (pg : 3 ≤ p) (le : p ≤ q)
    (lo : 3/8 ≤ a) (hi : a ≤ 2/5) : apJoint (2*(p*q)) a := by
  rcases le_total a (13/34) with t|h1
  · refine apBand (u:=3/8) (v:=(1-2*(3/8))/(1-(3/8))^2) (w:=64033/100000)
      (m:=4) (r:=17) (z:=16327/1000) (y:=8030/1000)
      hp hq pg le lo hi ?_ lo ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    all_goals norm_num
    linarith only [t]
  rcases le_total a (45/116) with t|h2
  · refine apBand (u:=13/34) (v:=(1-2*(13/34))/(1-(13/34))^2) (w:=61709/100000)
      (m:=13) (r:=58) (z:=14302/1000) (y:=7274/1000)
      hp hq pg le lo hi ?_ h1 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    all_goals norm_num
    linarith only [t]
  rcases le_total a (40/102) with t|h3
  · refine apBand (u:=45/116) (v:=(1-2*(45/116))/(1-(45/116))^2) (w:=59860/100000)
      (m:=11) (r:=51) (z:=12937/1000) (y:=6750/1000)
      hp hq pg le lo hi ?_ h2 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    all_goals norm_num
    linarith only [t]
  rcases le_total a (34/86) with t|h4
  · refine apBand (u:=40/102) (v:=(1-2*(40/102))/(1-(40/102))^2) (w:=58406/100000)
      (m:=9) (r:=43) (z:=11993/1000) (y:=6379/1000)
      hp hq pg le lo hi ?_ h3 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    all_goals norm_num
    linarith only [t]
  rcases le_total a (35/88) with t|h5
  · refine apBand (u:=34/86) (v:=(1-2*(34/86))/(1-(34/86))^2) (w:=57278/100000)
      (m:=9) (r:=44) (z:=11334/1000) (y:=6116/1000)
      hp hq pg le lo hi ?_ h4 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    all_goals norm_num
    linarith only [t]
  rcases le_total a (143/358) with t|h6
  · refine apBand (u:=35/88) (v:=(1-2*(35/88))/(1-(35/88))^2) (w:=56419/100000)
      (m:=36) (r:=179) (z:=10882/1000) (y:=5933/1000)
      hp hq pg le lo hi ?_ h5 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    all_goals norm_num
    linarith only [t]
  · refine apBand (u:=143/358) (v:=(1-2*(143/358))/(1-(143/358))^2) (w:=55790/100000)
      (m:=1) (r:=5) (z:=10739/1000) (y:=5875/1000)
      hp hq pg le lo hi ?_ h6 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    all_goals norm_num
    linarith only [hi]

theorem apUpperMiddle (hp : p.Prime) (hq : q.Prime) (pg : 3 ≤ p) (le : p ≤ q)
    (size : 10^9 ≤ 2*(p*q)) (lo : 3/8 ≤ a) (hi : a ≤ 2/5)
    (ks : K ⊆ Icc 1 (2*(p*q)-1)) (one : 1 ∈ K) : aoWins (2*(p*q)) a K :=
  (apWide hp hq pg le lo hi).2 size K ks one

#print axioms apWide
#print axioms apUpperMiddle
end Pairing.Work.Growth
