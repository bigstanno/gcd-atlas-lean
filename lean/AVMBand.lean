import AVMRow
noncomputable section
namespace Pairing.Work.Growth
open Finset Board Filter
open scoped Topology
set_option maxHeartbeats 3000000
variable {m n p q : ℕ} {a : ℝ}

variable {k i j r : ℕ} {w b B R H x y z c t s f l u g h v : ℝ}

/-- Each certificate covers a closed interval t ≤ 1 - 2a ≤ s.
The cutoff k is odd so the final sum consists entirely of (even,odd) pairs. -/
theorem avmBand (hq : q.Prime) (big : 25000 ≤ q) (cap : 6*q ≤ 5000000)
    (lo : t ≤ 1-2*a) (hi : 1-2*a ≤ s)
    (tp : 0 < t) (su : s < 1) (au : 1/5 ≤ t)
    (mr : m ≤ r) (ij : i ≤ j) (rp : 0 < r) (jp : 0 < j)
    (te : t = (m:ℝ)/r) (se : s = (i:ℝ)/j)
    (kp : 1 ≤ k) (ko : k%2=1) (ku : k ≤ 999)
    (lp : 0 ≤ l) (gp : 0 ≤ g) (up : 0 ≤ u) (hp : 0 ≤ h)
    (lc : l^j ≤ (2:ℝ)^(j-i)) (gc : g^j ≤ (3:ℝ)^(j-i))
    (uc : (2:ℝ)^(r-m) ≤ u^r) (hc : (3:ℝ)^(r-m) ≤ h^r)
    (bp : 0 ≤ B) (be : B ≤ ((1+l)/2)*((2+g)/3))
    (rl : 3/2 ≤ R) (re : (2-1/u)*(2-1/h) ≤ R)
    (fp : 0 ≤ f) (fc : f^r ≤ (25000:ℝ)^m) (hl : 1 ≤ H) (he : 1 ≤ (H-1)*f)
    (xp : 0 ≤ x) (xc : x^r ≤ ((150000:ℝ)/k)^m)
    (yp : 0 < y) (yc : y^r ≤ (k:ℝ)^m)
    (zp : 0 ≤ z) (zc : z^r ≤ (150000:ℝ)^m)
    (cp : 0 ≤ c) (cc : (5000000:ℝ)^i ≤ c^j)
    (vu : v ≤ 1) (sl : 1-2*((1-s)/2) ≤ v*(1-(1-s)/2)^2)
    (gap : v^2 ≤ (999/1000)*w^2)
    (wp : 0 ≤ w) (wu : w*H ≤ 1) (fee : R+s ≤ (1-w*H)*B*x)
    (bl : 0 ≤ b) (bu : b*H ≤ 1) (first : R+s ≤ (1-b*H)*B*z)
    (win : (1+713/1000*(1/(t*y)-1/(s*c)))*w^2 < b^2) :
    1 < nScore a (2*(3*q)) := by
  rw [← mul_assoc]
  let n := 6*q
  have size : 150000 ≤ n := by unfold n; omega
  have sz : (150000:ℝ) ≤ n := by exact_mod_cast size
  have qsz : (25000:ℝ) ≤ q := by exact_mod_cast big
  have ap : 0 < a := by linarith
  have ah : 2*a < 1 := by linarith
  have atp : a ≤ 2/5 := by linarith
  have ls : (↑(j-i:ℕ):ℝ)/j ≤ 2*a := by
    rw [Nat.cast_sub ij,sub_div,div_self (by positivity)]
    linarith only [hi,se]
  have us : 2*a ≤ (↑(r-m:ℕ):ℝ)/r := by
    rw [Nat.cast_sub mr,sub_div,div_self (by positivity)]
    linarith only [lo,te]
  obtain ⟨base,rates⟩ := avmParams ap gp
    (amRoot (by norm_num) lp _ _ jp lc ls) (amRoot (by norm_num) gp _ _ jp gc ls)
    (avmCap (by norm_num) (by norm_num) up rp uc us)
    (avmCap (by norm_num) (by norm_num) hp rp hc us) be re
  have ht := te.symm.le.trans lo
  have fz := amRoot (by linarith : (1:ℝ) ≤ q) fp m r rp
    (fc.trans (pow_le_pow_left₀ (by norm_num) qsz m)) ht
  have inf := avmInflate ap hq (by omega) (he.trans
    (mul_le_mul_of_nonneg_left fz (sub_nonneg.mpr hl)))
  have firstRow := avmRow hq big ap atp (le_refl 1) base rl rates inf bl bu bp (x:=z)
    (by
      rw [Nat.cast_one,div_one]
      exact amRoot (by linarith : (1:ℝ) ≤ n) zp m r rp
        (zc.trans (pow_le_pow_left₀ (by norm_num) sz m)) ht) (by linarith only [hi,first])
  simp only [Nat.cast_one,one_mul] at firstRow
  have lead := amLead (show 4 ≤ n by omega) ap ah
    (amGap (by omega) ah (show 0 ≤ (1-s)/2 by linarith)
      (by linarith only [hi]) vu (show 1-w^2 ≤ 1 by linarith only [sq_nonneg w]) sl
      (by linarith only [gap]))
  refine avmScore (show 4 ≤ n by omega) ap ah lead kp (by omega) firstRow ?_ ?_ win
  · intro d hd dk
    have dp : (1:ℝ) ≤ d := by exact_mod_cast hd
    have kr : (k:ℝ) ≤ 999 := by exact_mod_cast ku
    have kp' : (1:ℝ) ≤ k := by exact_mod_cast kp
    have h1 : 1 ≤ (150000:ℝ)/k := (one_le_div (by linarith)).mpr (by linarith)
    have dx := (div_le_div_of_nonneg_right sz (Nat.cast_nonneg k)).trans
      (div_le_div_of_nonneg_left (Nat.cast_nonneg n) (by linarith : (0:ℝ) < d)
        (by exact_mod_cast dk : (d:ℝ) ≤ k))
    exact avmRow hq big ap atp hd base rl rates inf wp wu bp
      (amRoot (h1.trans dx) xp m r rp (xc.trans (pow_le_pow_left₀ (by positivity) dx m)) ht)
      (by linarith only [hi,fee])
  · have ko' : (n-1)%2=1 := by unfold n; omega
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

#print axioms avmBand

end Pairing.Work.Growth
