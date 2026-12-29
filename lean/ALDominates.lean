import ALInterval
noncomputable section
namespace Pairing.Work.Growth
open Finset
set_option maxHeartbeats 2500000
variable {a b : ℝ} {n d q : ℕ}

variable {l r : alTab}
attribute [local irreducible] afPart ahDom alLP alHN alCost alP alN

theorem alDominates (hn : 4 ≤ n) (prime : q.Prime) (uq : q ≤ n-1)
    (lv : alValid n l = true) (rv : alValid n r = true)
    (lo : alTime l ≤ a) (up : a ≤ alTime r)
    (test : alHN n 1 l r + alHN n q l r + alCost n l r < alLP n 1 l r + alLP n q l r) :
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
      -(a^2 * (alLoss n j l r:ℝ)) ≤ C * afPart (n-1) a j := by
    unfold C
    rw [mul_assoc]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (alMinor hn jd ap).1 fp)
    rw [mul_min_of_nonneg _ _ fp,mul_zero]
    refine le_min (le_trans ?_ (alInterval hn jd ju lv rv lo up)) (by exact neg_nonpos.mpr (by positivity))
    rw [← mul_neg]
    apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
    have bound : (alHN n j l r : ℝ) ≤ (alLoss n j l r:ℝ)+alLP n j l r := by
      exact_mod_cast (show alHN n j l r ≤ alLoss n j l r + alLP n j l r by unfold alLoss; omega)
    linarith only [bound]
  rw [ahWorst]
  intro S ss
  have sums := sum_le_sum (s:=S) fun j h => weak j (mem_Icc.mp (ss h)).1 (mem_Icc.mp (ss h)).2
  rw [sum_neg_distrib,← mul_sum,← mul_sum] at sums
  have all : ∑ j ∈ S, (alLoss n j l r:ℝ) ≤ (alCost n l r:ℝ) := by
    rw [alTotal]
    exact sum_le_sum_of_subset_of_nonneg ss fun _ _ _ => by positivity
  have below : -(a^2 * (alCost n l r:ℝ)) ≤ C * ahNet n a S :=
    (neg_le_neg (mul_le_mul_of_nonneg_left all (sq_nonneg _))).trans sums
  have win : (alCost n l r : ℝ) < E 1 + E q := by
    have t : (alHN n 1 l r:ℝ) + alHN n q l r + alCost n l r <
        (alLP n 1 l r:ℝ) + alLP n q l r := by exact_mod_cast test
    unfold E
    linarith only [t]
  have two := add_le_add (strong 1 le_rfl (by omega) (.inl rfl))
    (strong q prime.pos uq (.inr prime))
  have good : a^2 * (alCost n l r:ℝ) < C * ahNet n a {1,q} := by
    rw [ahNet,sum_insert (by simpa using Ne.symm prime.ne_one),sum_singleton,mul_add]
    rw [← mul_add] at two
    exact (mul_lt_mul_of_pos_left win (pow_pos ap 2)).trans_le two
  apply lt_of_mul_lt_mul_left _ cp
  rw [mul_zero,mul_add]
  linarith only [good,below]

#print axioms alDominates
end Pairing.Work.Growth
