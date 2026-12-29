import AWLScore
noncomputable section
namespace Pairing.Work.Growth
open Finset Board Filter
open scoped Topology
set_option maxHeartbeats 3000000
variable {m n p q d k : ℕ} {a : ℝ}

variable {i j r : ℕ} {w b B R x y z c t s f l u g v F G X Y : ℝ}

private theorem awlAll (hp : p.Prime) (hq : q.Prime) (pg : 3 ≤ p) (le : p ≤ q)
    (size : 500000 ≤ 2*(p*q)) (ap : 0 < a) (ah : 2*a < 1)
    (base : B ≤ ahB 2 a) (rt : (1-R)*(2:ℝ)^(2*a) ≤ 1)
    (bp : 0 ≤ B) (rp : 0 < r) (ht : (m:ℝ)/r ≤ 1-2*a)
    (kp : 1 ≤ k) (ku : k ≤ 999) (xp : 0 ≤ x) (xc : x^r ≤ ((500000:ℝ)/k)^m)
    (wp : 0 ≤ w) (wu : w ≤ 1) (fee : (1+3*w)*(1+R)+(1-2*a) ≤ (1-w)*B*x) :
    let n := 2*(p*q)
    ∀ d : ℕ, 1 ≤ d → d ≤ k → w^2*amMass n a ≤
      ((d:ℝ)*(1-2*a))^2 * ahQ n (ahL n d a (2*a)) := by
  intro n d hd dk
  have sz : (500000:ℝ) ≤ n := by exact_mod_cast size
  have dp : (1:ℝ) ≤ d := by exact_mod_cast hd
  have kr : (k:ℝ) ≤ 999 := by exact_mod_cast ku
  have kp' : (1:ℝ) ≤ k := by exact_mod_cast kp
  have h1 : 1 ≤ (500000:ℝ)/k := (one_le_div (by linarith)).mpr (by linarith)
  have dx := (div_le_div_of_nonneg_right sz (Nat.cast_nonneg k)).trans
    (div_le_div_of_nonneg_left (Nat.cast_nonneg n) (by linarith : (0:ℝ) < d)
      (by exact_mod_cast dk : (d:ℝ) ≤ k))
  exact awlRow hp hq pg le (by omega) ap ah hd base rt wp wu bp
    (amRoot (h1.trans dx) xp m r rp (xc.trans (pow_le_pow_left₀ (by positivity) dx m)) ht) fee

/-- Each certificate covers a closed interval t ≤ 1 - 2a ≤ s. -/
theorem awlBand (hp : p.Prime) (hq : q.Prime) (pg : 3 ≤ p) (le : p ≤ q)
    (size : 500000 ≤ 2*(p*q)) (cap : 2*(p*q) ≤ 5000000)
    (lo : t ≤ 1-2*a) (hi : 1-2*a ≤ s)
    (tp : 0 < t) (su : s < 1) (au : 1/5 ≤ t)
    (mr : m ≤ r) (ij : i ≤ j) (rp : 0 < r) (jp : 0 < j)
    (te : t = (m:ℝ)/r) (se : s = (i:ℝ)/j)
    (kp : 7 ≤ k) (ko : k%2=1) (ku : k ≤ 999)
    (lp : 0 ≤ l) (up : 0 ≤ u)
    (lc : l^j ≤ (2:ℝ)^(j-i)) (uc : (2:ℝ)^(r-m) ≤ u^r)
    (bp : 0 ≤ B) (be : B ≤ (1+l)/2)
    (ru : R ≤ 1) (re : (1-R)*u ≤ 1)
    (xp : 0 ≤ x) (xc : x^r ≤ ((500000:ℝ)/k)^m)
    (yp : 0 < y) (yc : y^r ≤ (k:ℝ)^m)
    (zp : 0 ≤ z) (zc : z^r ≤ ((500000:ℝ)/1)^m)
    (fp : 0 ≤ f) (fc : f^r ≤ ((500000:ℝ)/3)^m)
    (gp : 0 ≤ g) (gc : g^r ≤ ((500000:ℝ)/7)^m)
    (cp : 0 ≤ c) (cc : (5000000:ℝ)^i ≤ c^j)
    (vu : v ≤ 1) (sl : 1-2*((1-s)/2) ≤ v*(1-(1-s)/2)^2)
    (gap : v^2 ≤ (999/1000)*w^2)
    (wp : 0 ≤ w) (wu : w ≤ 1) (fee : (1+3*w)*(1+R)+s ≤ (1-w)*B*x)
    (bl : 0 ≤ b) (bu : b ≤ 1) (first : (1+3*b)*(1+R)+s ≤ (1-b)*B*z)
    (fl : 0 ≤ F) (fu : F ≤ 1) (front : (1+3*F)*(1+R)+s ≤ (1-F)*B*f)
    (gl : 0 ≤ G) (gu : G ≤ 1) (nexts : (1+3*G)*(1+R)+s ≤ (1-G)*B*g)
    (fg : w^2 ≤ F^2) (gg : w^2 ≤ G^2) (bounds : awlJ a X Y)
    (win : (1+713/1000*(1/(t*y)-1/(s*c)))*w^2 <
      b^2+X*(F^2-w^2)+Y*(G^2-w^2)) : 1 < nScore a (2*(p*q)) := by
  let n := 2*(p*q)
  have size' : 500000 ≤ n := size
  have ap : 0 < a := by linarith
  have ah : 2*a < 1 := by linarith
  have atp : a ≤ 2/5 := by linarith
  have ls : (↑(j-i:ℕ):ℝ)/j ≤ 2*a := by
    rw [Nat.cast_sub ij,sub_div,div_self (by positivity)]
    linarith only [hi,se]
  have us : 2*a ≤ (↑(r-m:ℕ):ℝ)/r := by
    rw [Nat.cast_sub mr,sub_div,div_self (by positivity)]
    linarith only [lo,te]
  have base := awlPair ap (amRoot (by norm_num) lp _ _ jp lc ls) be
  have rt := (mul_le_mul_of_nonneg_left
    (avmCap (by norm_num) (by norm_num) up rp uc us) (sub_nonneg.mpr ru)).trans re
  have ht := te.symm.le.trans lo
  have firstRow := awlAll hp hq pg le size ap ah base rt bp rp ht
    (le_refl 1) (by decide) zp (by simpa using zc) bl bu (by linarith only [hi,first])
    1 le_rfl le_rfl
  simp only [Nat.cast_one,one_mul] at firstRow
  have lead := amLead (show 4 ≤ n by omega) ap ah
    (amGap (by omega) ah (show 0 ≤ (1-s)/2 by linarith)
      (by linarith only [hi]) vu (show 1-w^2 ≤ 1 by linarith only [sq_nonneg w]) sl
      (by linarith only [gap]))
  refine awlScore (show 4 ≤ n by omega) ap ah lead kp (by omega)
    firstRow bounds fg gg ?_ ?_ ?_ ?_ win
  · exact awlAll hp hq pg le size ap ah base rt bp rp ht
      (by decide : 1 ≤ 3) (by decide) fp (by simpa using fc) fl fu (by linarith only [hi,front])
  · exact awlAll hp hq pg le size ap ah base rt bp rp ht
      (by decide : 1 ≤ 7) (by decide) gp (by simpa using gc) gl gu (by linarith only [hi,nexts])
  · exact awlAll hp hq pg le size ap ah base rt bp rp ht
      (by omega) ku xp xc wp wu (by linarith only [hi,fee])
  · have kp : 1 ≤ k := by omega
    have ko' : (n-1)%2=1 := by unfold n; omega
    have kp' : (1:ℝ) ≤ k := by exact_mod_cast kp
    have hi' : (↑(n-1:ℕ):ℝ) ≤ 5000000 := by exact_mod_cast (show n-1 ≤ 5000000 by unfold n; omega)
    have hn' : (1:ℝ) ≤ (↑(n-1:ℕ):ℝ) := by exact_mod_cast (show 1 ≤ n-1 by omega)
    have hu := avmCap (Nat.cast_nonneg _) hn' cp jp
      ((pow_le_pow_left₀ (Nat.cast_nonneg _) hi' i).trans cc) (hi.trans se.le)
    have hy := amRoot kp' yp.le m r rp yc ht
    refine (avtTail ap atp kp ko (by omega : k ≤ n-1) ko').trans ?_
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    exact sub_le_sub (one_div_le_one_div_of_le (mul_pos tp yp)
      (mul_le_mul lo hy yp.le (by linarith))) (one_div_le_one_div_of_le
        (mul_pos (sub_pos.mpr ah) (Real.rpow_pos_of_pos (zero_lt_one.trans_le hn') _))
        (mul_le_mul hi hu (by positivity) (by linarith)))

#print axioms awlBand

end Pairing.Work.Growth
