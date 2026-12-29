import AOCharge
import AOWide
import AOThinZone
noncomputable section
namespace Pairing.Work.Growth
open Finset
set_option maxHeartbeats 2100000
variable {n d e r g : ℕ} {a : ℝ}

variable {u v w z : ℝ} {m p q : ℕ} {K : Finset ℕ}

theorem aoBlock {k : ℕ} (size : 10^8 ≤ n) (kp : 1 ≤ k) (hk : k*(k+1) ≤ n-1) (ap : 0 < a) (au : 2*a < 1)
    (first : (948/1000:ℝ)^2 * amMass n a ≤ (1-2*a)^2 * ahQ n (ahL n 1 a (2*a)))
    (pos : ∀ d, 1 ≤ d → d ≤ k → 0 < anGain n ((n-1)/d) 1 d a)
    (ks : K ⊆ Icc 1 (n-1)) (one : 1 ∈ K)
    (up : 0 ≤ u) (lo : u ≤ a) (ru : v ≤ 1) (wp : 0 ≤ w)
    (slope : 1-2*u ≤ v*(1-u)^2) (gap : v^2 ≤ (999/1000)*w)
    (rr : 0 < r) (ht : (m:ℝ)/r ≤ 1-2*a) (mp : 0 < m)
    (zp : 0 < z) (zk : z^r ≤ (k:ℝ)^m)
    (win : (1+2*(1/((m:ℝ)/r*z)))*w < (948/1000:ℝ)^2) : aoWins n a K := by
  have cu : 1-w ≤ 1 := by linarith
  have lead := amLead (by omega : 4 ≤ n) ap au
    (amGap (by omega) au up lo ru cu slope (by linarith only [gap]))
  have tp : 0 < (m:ℝ)/r := by positivity
  have tail : 1 / ((1-2*a)*((k:ℕ):ℝ)^(1-2*a)) ≤ 1 / ((m:ℝ)/r*z) :=
    one_div_le_one_div_of_le (mul_pos tp zp)
      (mul_le_mul ht (amRoot (by exact_mod_cast kp) zp.le m r rr zk ht)
        zp.le (tp.le.trans ht))
  exact aoDom (by omega) ap au lead first cu kp hk pos tail (by linarith only [win]) ks one

/-- On the middle band it suffices to include the all-pair term. -/
theorem aoMiddle (hp : p.Prime) (hq : q.Prime) (pg : 3 ≤ p) (le : p ≤ q)
    (size : 10^8 ≤ 2*(p*q)) (lo : 1/4 ≤ a) (hi : a ≤ 3/8)
    (ks : K ⊆ Icc 1 (2*(p*q)-1)) (one : 1 ∈ K) : aoWins (2*(p*q)) a K := by
  have first := anFirst hp hq pg le size lo hi
  have pos (d : ℕ) (dp : 1 ≤ d) (u : d ≤ 2500) : 0 < anGain (2*(p*q)) ((2*(p*q)-1)/d) 1 d a :=
    aoThinZone hp hq pg le dp (by omega) lo hi
  have ap : 0 < a := by linarith
  have au : 2*a < 1 := by linarith
  rcases le_total a (26/94) with t|h1
  · refine aoBlock (k:=2500) (u:=1/4) (v:=(1-2*(1/4))/(1-(1/4))^2) (w:=79092/100000)
      (m:=21) (r:=47) (z:=3297/100) size (by decide) (by omega) ap au first pos ks one ?_ lo
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    all_goals norm_num
    linarith only [t]
  rcases le_total a (23/76) with t|h2
  · refine aoBlock (k:=2500) (u:=26/94) (v:=(1-2*(26/94))/(1-(26/94))^2) (w:=72972/100000)
      (m:=15) (r:=38) (z:=2194/100) size (by decide) (by omega) ap au first pos ks one ?_ h1
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    all_goals norm_num
    linarith only [t]
  rcases le_total a (35/108) with t|h3
  · refine aoBlock (k:=2500) (u:=23/76) (v:=(1-2*(23/76))/(1-(23/76))^2) (w:=65948/100000)
      (m:=19) (r:=54) (z:=1568/100) size (by decide) (by omega) ap au first pos ks one ?_ h2
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    all_goals norm_num
    linarith only [t]
  rcases le_total a (17/50) with t|h4
  · refine aoBlock (k:=2500) (u:=35/108) (v:=(1-2*(35/108))/(1-(35/108))^2) (w:=59369/100000)
      (m:=8) (r:=25) (z:=1222/100) size (by decide) (by omega) ap au first pos ks one ?_ h3
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    all_goals norm_num
    linarith only [t]
  rcases le_total a (45/128) with t|h5
  · refine aoBlock (k:=2500) (u:=17/50) (v:=(1-2*(17/50))/(1-(17/50))^2) (w:=54021/100000)
      (m:=19) (r:=64) (z:=1020/100) size (by decide) (by omega) ap au first pos ks one ?_ h4
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    all_goals norm_num
    linarith only [t]
  rcases le_total a (18/50) with t|h6
  · refine aoBlock (k:=2500) (u:=45/128) (v:=(1-2*(45/128))/(1-(45/128))^2) (w:=49902/100000)
      (m:=7) (r:=25) (z:=894/100) size (by decide) (by omega) ap au first pos ks one ?_ h5
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    all_goals norm_num
    linarith only [t]
  rcases le_total a (41/112) with t|h7
  · refine aoBlock (k:=2500) (u:=18/50) (v:=(1-2*(18/50))/(1-(18/50))^2) (w:=46777/100000)
      (m:=15) (r:=56) (z:=813/100) size (by decide) (by omega) ap au first pos ks one ?_ h6
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    all_goals norm_num
    linarith only [t]
  rcases le_total a (20/54) with t|h8
  · refine aoBlock (k:=2500) (u:=41/112) (v:=(1-2*(41/112))/(1-(41/112))^2) (w:=44472/100000)
      (m:=7) (r:=27) (z:=760/100) size (by decide) (by omega) ap au first pos ks one ?_ h7
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    all_goals norm_num
    linarith only [t]
  rcases le_total a (59/158) with t|h9
  · refine aoBlock (k:=2500) (u:=20/54) (v:=(1-2*(20/54))/(1-(20/54))^2) (w:=42812/100000)
      (m:=20) (r:=79) (z:=724/100) size (by decide) (by omega) ap au first pos ks one ?_ h8
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    all_goals norm_num
    linarith only [t]
  · refine aoBlock (k:=2500) (u:=59/158) (v:=(1-2*(59/158))/(1-(59/158))^2) (w:=41623/100000)
      (m:=1) (r:=4) (z:=707/100) size (by decide) (by omega) ap au first pos ks one ?_ h9
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    all_goals norm_num
    linarith only [hi]

theorem aoUpperMiddle (hp : p.Prime) (hq : q.Prime) (pg : 3 ≤ p) (le : p ≤ q)
    (size : 10^10 ≤ 2*(p*q)) (lo : 3/8 ≤ a) (hi : a ≤ 2/5)
    (ks : K ⊆ Icc 1 (2*(p*q)-1)) (one : 1 ∈ K) : aoWins (2*(p*q)) a K := by
  have first := aoWideFirst hp hq pg le size lo hi
  have pos (d : ℕ) (dp : 1 ≤ d) (u : d ≤ 25000) :
      0 < anGain (2*(p*q)) ((2*(p*q)-1)/d) 1 d a :=
    aoWideZone hp hq pg le dp (by omega) lo hi
  have ap : 0 < a := by linarith
  have au : 2*a < 1 := by linarith
  rcases le_total a (31/80) with t|t
  · refine aoBlock (k:=25000) (u:=3/8) (v:=(1-2*(3/8))/(1-(3/8))^2) (w:=411/1000)
      (m:=9) (r:=40) (z:=9) (by omega) (by decide) (by omega) ap au first pos ks one ?_ lo
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    all_goals norm_num
    linarith only [t]
  · refine aoBlock (k:=25000) (u:=31/80) (v:=(1-2*(31/80))/(1-(31/80))^2) (w:=362/1000)
      (m:=1) (r:=5) (z:=15/2) (by omega) (by decide) (by omega) ap au first pos ks one ?_ t
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    all_goals norm_num
    linarith only [hi]

#print axioms aoMiddle
#print axioms aoUpperMiddle
end Pairing.Work.Growth
