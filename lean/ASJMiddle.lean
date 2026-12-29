import ARFirst
import APCut
noncomputable section
namespace Pairing.Work.Growth
open Finset Board
set_option maxHeartbeats 2100000
variable {n k p q m r : ℕ} {a b c h u v w y z : ℝ}

/-- Keep the first row's full square. The loss before squaring is at most
37/6 times n^(2a), with a base of at least 6/5 times n. -/
private theorem asjFirst (hp : p.Prime) (hq : q.Prime) (pg : 3 ≤ p)
    (le : p ≤ q) (size : 10^7 ≤ 2*(p*q)) (lo : 1/4 ≤ a) (hi : a ≤ 3/8)
    (root : z ≤ ((2*(p*q):ℕ):ℝ)^(1-2*a))
    (bl : 0 ≤ b) (bu : b ≤ 1) (loss : 37/6 ≤ (1-b)*(6/5)*z) :
    let n := 2*(p*q)
    b^2 * amMass n a ≤ (1-2*a)^2 * ahQ n (ahL n 1 a (2*a)) := by
  intro n
  have hn : 4 ≤ n := by unfold n; omega
  have np : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have cost : z * (n:ℝ)^(2*a) ≤ n := by
    refine (mul_le_mul_of_nonneg_right root (by positivity : 0 ≤ (n:ℝ)^(2*a))).trans_eq ?_
    rw [← Real.rpow_add np,sub_add_cancel,Real.rpow_one]
  have base : 6/5 ≤ ahB n a := anBase hp hq pg le lo hi
  have rates : (∑ e ∈ n.divisors, anRate e a) + (1-2*a) ≤ 37/6 := by
    have r : (∑ e ∈ n.divisors, anRate e a) ≤ 17/3 := anRateSum hp hq pg le lo hi
    linarith only [r,lo]
  have bp : 0 < ahB n a := by linarith
  have b' := sub_nonneg.mpr bu
  have fee : ((∑ e ∈ n.divisors, anRate e a) + (1-2*a)) * (n:ℝ)^(2*a) ≤
      (1-b)*((n:ℝ)*ahB n a) := by
    refine le_trans (mul_le_mul_of_nonneg_right (rates.trans loss) (by positivity)) ?_
    linarith only [mul_le_mul_of_nonneg_left cost (show 0 ≤ (1-b)*(6/5) by positivity),
      mul_le_mul_of_nonneg_left base (show 0 ≤ (1-b)*(n:ℝ) by positivity)]
  rw [amMass,← mul_pow]
  have bp' : 0 ≤ b * ((n:ℝ)*ahB n a) := by positivity
  refine le_trans (le_of_eq (congrArg (fun t : ℝ => t^2) (max_eq_left bp').symm)) ?_
  refine anSquared ?_ (by linarith) ?_
  · intro i
    unfold ahL ahPower
    split <;> positivity
  intro j
  have row := anLineSharp hn (by decide : 1 ≤ 1) (by linarith : 0 < a) (by linarith) j
  simp only [Nat.cast_one,Real.one_rpow,mul_one,one_mul] at row
  linarith only [row,fee]

/-- Variable first-row credit, with a single tail beyond k. -/
private theorem asjScore (hn : 4 ≤ n) (ap : 0 < a) (au : 2*a < 1)
    (lead : c * amMass n a ≤ ahLead n a)
    (first : b^2 * amMass n a ≤ (1-2*a)^2 * ahQ n (ahL n 1 a (2*a)))
    (cu : c ≤ 1) (kp : 1 ≤ k) (hk : k*(k+1) ≤ n-1)
    (pos : ∀ d, 1 ≤ d → d ≤ k → 0 < anGain n ((n-1)/d) 1 d a)
    (tail : 1 / ((1-2*a)*(k:ℝ)^(1-2*a)) ≤ h)
    (win : h*(1-c) < b^2-(1-c)) : 1 < nScore a n := by
  have hp : 0 ≤ h := le_trans (one_div_nonneg.mpr
    (mul_nonneg (sub_nonneg.mpr au.le) (by positivity))) tail
  have h₁ : (b^2-(1-c))*amMass n a ≤ ahMult n a * afPart (n-1) a 1 := by
    have one : afJ a 1 = 1 := by simpa using afJSum ap (show 0 < 1 by decide)
    have ua : 0 < 1-a := by linarith
    have x : ahQ n (ahX n 1 a) ≤ (n:ℝ)^2 / (1-a)^2 := by
      rw [le_div_iff₀ (by positivity)]
      simpa [mul_comm] using (ahXHi hn (d:=1) le_rfl ap au)
    have z' := mul_le_mul_of_nonneg_left x (mul_nonneg (sq_nonneg (1-2*a)) (ahVPos hn a))
    rw [ahMult,mul_assoc,ahScale hn,one,one_mul]
    change c * amMass n a ≤ amMass n a - _ at lead
    linarith only [lead,z',first]
  have cp := sub_nonneg.mpr cu
  have good : 0 < afPart (n-1) a 1 := by
    have z' := lt_of_le_of_lt (mul_nonneg hp cp) win
    exact pos_of_mul_pos_right ((mul_pos z' (amMassPos hn ap)).trans_le h₁)
      (by unfold ahMult; positivity)
  have h₂ := aoCharge hn ap au lead cu kp hk pos tail good.le
  apply arScoreOfFirst hn ap
  apply lt_of_mul_lt_mul_left _ (by positivity : 0 ≤ (1-2*a)^2*((n:ℝ)^a)^2)
  unfold ahMult at h₁
  linarith only [h₁,h₂,mul_lt_mul_of_pos_right win (amMassPos hn ap)]

private theorem asjBand (hp : p.Prime) (hq : q.Prime) (pg : 3 ≤ p) (le : p ≤ q)
    (size : 10^7 ≤ 2*(p*q)) (lo : 1/4 ≤ a) (hi : a ≤ 3/8)
    (up : 0 < u) (ul : u ≤ a) (ru : v ≤ 1)
    (slope : 1-2*u ≤ v*(1-u)^2) (wp : 0 ≤ w) (gap : v^2 ≤ (999/1000)*w)
    (mp : 0 < m) (rr : 0 < r) (ht : (m:ℝ)/r ≤ 1-2*a)
    (yp : 0 < y) (yk : y^r ≤ (416:ℝ)^m)
    (zp : 0 ≤ z) (zk : z^r ≤ ((10:ℝ)^7)^m)
    (bl : 0 ≤ b) (bu : b ≤ 1) (loss : 37/6 ≤ (1-b)*(6/5)*z)
    (win : (1+1/((m:ℝ)/r*y))*w < b^2) : 1 < nScore a (2*(p*q)) := by
  have ap : 0 < a := by linarith
  have au : 2*a < 1 := by linarith
  have cu : 1-w ≤ 1 := by linarith
  have lead := amLead (by omega : 4 ≤ 2*(p*q)) ap au
    (amGap (by omega) au up.le ul ru cu slope (by linarith only [gap]))
  have tp : 0 < (m:ℝ)/r := by positivity
  have tail : 1 / ((1-2*a)*((416:ℕ):ℝ)^(1-2*a)) ≤ 1 / ((m:ℝ)/r*y) :=
    one_div_le_one_div_of_le (mul_pos tp yp)
      (mul_le_mul ht (amRoot (by norm_num) yp.le m r rr (by push_cast; exact yk) ht)
        yp.le (tp.le.trans ht))
  have sz : (10:ℝ)^7 ≤ ((2*(p*q):ℕ):ℝ) := by exact_mod_cast size
  have root := amRoot (by linarith only [sz] : 1 ≤ ((2*(p*q):ℕ):ℝ)) zp m r rr
    (zk.trans (pow_le_pow_left₀ (by positivity) sz m)) ht
  exact asjScore (by omega) ap au lead (asjFirst hp hq pg le size lo hi root bl bu loss) cu
    (by decide : 1 ≤ 416) (by omega) (fun d hd _ => apCut hp hq pg le hd (by omega) lo hi)
    tail (by linarith only [win])

theorem asjMiddle (hp : p.Prime) (hq : q.Prime) (pg : 3 ≤ p) (le : p ≤ q)
    (size : 10^7 ≤ 2*(p*q)) (lo : 1/4 ≤ a) (hi : a ≤ 3/8) :
    1 < nScore a (2*(p*q)) := by
  rcases le_total a (17/56) with t|h1
  · refine asjBand (u:=1/4) (v:=(1-2*(1/4))/(1-(1/4))^2) (w:=79092/100000)
      (m:=11) (r:=28) (y:=1068/100) (z:=562) (b:=9908/10000)
      hp hq pg le size lo hi ?_ lo ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    all_goals norm_num
    linarith only [t]
  rcases le_total a (25/74) with t|h2
  · refine asjBand (u:=17/56) (v:=(1-2*(17/56))/(1-(17/56))^2) (w:=65675/100000)
      (m:=12) (r:=37) (y:=707/100) (z:=186) (b:=9723/10000)
      hp hq pg le size lo hi ?_ h1 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    all_goals norm_num
    linarith only [t]
  rcases le_total a (5/14) with t|h3
  · refine asjBand (u:=25/74) (v:=(1-2*(25/74))/(1-(25/74))^2) (w:=54770/100000)
      (m:=2) (r:=7) (y:=560/100) (z:=99) (b:=9480/10000)
      hp hq pg le size lo hi ?_ h2 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    all_goals norm_num
    linarith only [t]
  rcases le_total a (14/38) with t|h4
  · refine asjBand (u:=5/14) (v:=(1-2*(5/14))/(1-(5/14))^2) (w:=47846/100000)
      (m:=5) (r:=19) (y:=488/100) (z:=69) (b:=9255/10000)
      hp hq pg le size lo hi ?_ h3 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    all_goals norm_num
    linarith only [t]
  · refine asjBand (u:=14/38) (v:=(1-2*(14/38))/(1-(14/38))^2) (w:=43567/100000)
      (m:=1) (r:=4) (y:=451/100) (z:=56) (b:=9082/10000)
      hp hq pg le size lo hi ?_ h4 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    all_goals norm_num
    linarith only [hi]

#print axioms asjMiddle
end Pairing.Work.Growth
