import ANProxy
noncomputable section
namespace Pairing.Work.Growth
open Finset
set_option maxHeartbeats 2500000
variable {a b : ℝ} {n d q : ℕ}

variable {l r : alTab} {R : ℕ → ℕ}
attribute [local irreducible] afPart ahDom alLP alHN anCost alP alN

theorem anDominates (hn : 4 ≤ n) (prime : q.Prime) (uq : q ≤ n-1)
    (lv : alValid n l = true) (rv : alValid n r = true)
    (lo : alTime l ≤ a) (up : a ≤ alTime r)
    (good : anCheck n R)
    (test : alHN n 1 l r + alHN n q l r + anCost n R l r < alLP n 1 l r + alLP n q l r) :
    ahDom n a {1,q} := by
  have ap := (alTimePos lv).trans_le lo
  have fp : 0 ≤ alFactor l r := by unfold alFactor; positivity
  let C := alFactor l r * (ahPop n * ((n:ℝ)^a)^6)
  have cp : 0 ≤ C := mul_nonneg fp (mul_nonneg (ahPopPos hn).le (by positivity))
  let E (j : ℕ) := (alLP n j l r:ℝ) - alHN n j l r
  have strong (j : ℕ) (jd : 1 ≤ j) (ju : j ≤ n-1) (hj : j=1 ∨ j.Prime) :
      a^2 * E j ≤ C * afPart (n-1) a j := by
    unfold C
    rw [mul_assoc, (alMinor hn jd ap).2 hj]
    exact alInterval hn jd ju lv rv lo up
  have weak (j : ℕ) (jd : 1 ≤ j) (ju : j ≤ n-1) :
      -(a^2 * (alLoss n (R j) l r:ℝ)) ≤ C * afPart (n-1) a j := by
    unfold C
    rw [mul_assoc]
    have w := good ⟨j-1,by omega⟩
    dsimp only at w
    rw [Nat.sub_add_cancel jd] at w
    obtain ⟨le,bd,same,dv,one⟩ := w
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (anReplace hn ap jd le same dv one) fp)
    rw [mul_min_of_nonneg _ _ fp,mul_zero]
    refine le_min (le_trans ?_ (alInterval hn (jd.trans le) bd lv rv lo up)) (by exact neg_nonpos.mpr (by positivity))
    rw [← mul_neg]
    apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
    have bound : (alHN n (R j) l r : ℝ) ≤ (alLoss n (R j) l r:ℝ)+alLP n (R j) l r := by
      exact_mod_cast (show alHN n (R j) l r ≤ alLoss n (R j) l r + alLP n (R j) l r by unfold alLoss; omega)
    linarith only [bound]
  rw [ahWorst]
  intro S ss
  have sums := sum_le_sum (s:=S) fun j h => weak j (mem_Icc.mp (ss h)).1 (mem_Icc.mp (ss h)).2
  rw [sum_neg_distrib,← mul_sum,← mul_sum] at sums
  have all : ∑ j ∈ S, (alLoss n (R j) l r:ℝ) ≤ (anCost n R l r:ℝ) := by
    rw [anTotal]
    exact sum_le_sum_of_subset_of_nonneg ss fun _ _ _ => by positivity
  have below : -(a^2 * (anCost n R l r:ℝ)) ≤ C * ahNet n a S :=
    (neg_le_neg (mul_le_mul_of_nonneg_left all (sq_nonneg _))).trans sums
  have win : (anCost n R l r : ℝ) < E 1 + E q := by
    have t : (alHN n 1 l r:ℝ) + alHN n q l r + anCost n R l r <
        (alLP n 1 l r:ℝ) + alLP n q l r := by exact_mod_cast test
    unfold E
    linarith only [t]
  have two := add_le_add (strong 1 le_rfl (by omega) (.inl rfl))
    (strong q prime.pos uq (.inr prime))
  have good : a^2 * (anCost n R l r:ℝ) < C * ahNet n a {1,q} := by
    rw [ahNet,sum_insert (by simpa using Ne.symm prime.ne_one),sum_singleton,mul_add]
    rw [← mul_add] at two
    exact (mul_lt_mul_of_pos_left win (pow_pos ap 2)).trans_le two
  apply lt_of_mul_lt_mul_left _ cp
  rw [mul_zero,mul_add]
  linarith only [good,below]

#print axioms anDominates

theorem anSegment (hn : 4 ≤ n) (prime : q.Prime) (uq : q ≤ n-1) {i : ℕ}
    (good : anCheck n R) (row : anRow n q i R) (lo : alAt i ≤ a) (up : a ≤ alAt (i+1)) :
    ahDom n a {1,q} := by
  obtain ⟨l,r,h⟩ := row
  simp only [anPass,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨lv,rv,e,f,t⟩ := h
  have eq (x : alTab) (j : ℕ) (ok : alValid n x = true)
      (s : x.k*2048 = alTick j*x.b) : alTime x = alAt j := by
    simp only [alValid,Bool.and_eq_true,decide_eq_true_eq] at ok
    have bp := ok.2.1
    rw [alTime,alAt,div_eq_div_iff (by positivity) (by norm_num)]
    exact_mod_cast s
  exact anDominates hn prime uq lv rv ((eq l i lv e).le.trans lo)
    (up.trans (eq r (i+1) rv f).ge) good t

theorem anAll (hn : 4 ≤ n) (prime : q.Prime) (uq : q ≤ n-1)
    (good : anCheck n R) (cert : ∀ i < 64, anRow n q i R) (lo : 1/2048 ≤ a) (up : a ≤ 1) :
    ahDom n a {1,q} := by
  have z : alAt 0 ≤ a := by norm_num [alAt,alTick]; exact lo
  have cover (i : ℕ) (hi : i < 64) (t : a ≤ alAt (i+1)) : ahDom n a {1,q} := by
    induction i with
    | zero => exact anSegment hn prime uq good (cert 0 hi) z t
    | succ i ih =>
      rcases le_total a (alAt (i+1)) with l|u
      · exact ih (by omega) l
      · exact anSegment hn prime uq good (cert (i+1) hi) u t
  exact cover 63 (by decide) (by norm_num [alAt,alTick]; exact up)

#print axioms anAll
end Pairing.Work.Growth
