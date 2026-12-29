import AWULeft
import AWURight
import AJConvex
noncomputable section
namespace Pairing.Work.Growth
open Finset Board Filter
open scoped Topology
set_option maxHeartbeats 3000000
variable {m n p q : ℕ} {a : ℝ}

private theorem awuEquiv {C : ℝ} (hn : 4 ≤ n) (a : ℝ) :
    ajNull n a < C*(n:ℝ)^(1-3*a) ↔
      zNull n ((n:ℝ)^(-3:ℝ)) a < C*(n:ℝ) := by
  have hm : 0 < (n:ℝ) := by linarith [show (4:ℝ) ≤ n by exact_mod_cast hn]
  rw [ajScale hn,div_lt_iff₀ (by positivity),
    ← Real.rpow_mul hm.le, show 1-3*a=1+(-3)*a by ring,
    Real.rpow_add hm,Real.rpow_one,mul_assoc]

/-- Dividing the shuffled sum by n^(-3a) makes the target constant.
The rescaled sum is convex in a, so checking the endpoints suffices. -/
theorem awuInterpolate {C : ℝ} (hn : 4 ≤ n)
    (l : ajNull n (3/8) < C*(n:ℝ)^(1-3*(3/8:ℝ)))
    (r : ajNull n (1/2) < C*(n:ℝ)^(1-3*(1/2:ℝ)))
    {a : ℝ} (lo : 3/8 ≤ a) (hi : a ≤ 1/2) :
    ajNull n a < C*(n:ℝ)^(1-3*a) := by
  rcases hi.eq_or_lt with e|lt
  · exact e.symm ▸ r
  have hm : 0 < (n:ℝ) := by linarith [show (4:ℝ) ≤ n by exact_mod_cast hn]
  rw [awuEquiv (C:=C) hn] at l r ⊢
  have c : 0 < 4-8*a := by linarith
  have d : 0 ≤ 8*a-3 := by linarith
  have mix := (zConvex n (r:=(n:ℝ)^(-3:ℝ)) (by positivity)).2
    (Set.mem_univ (3/8:ℝ)) (Set.mem_univ (1/2:ℝ)) c.le d (by ring)
  simp only [smul_eq_mul,show (4-8*a)*(3/8)+(8*a-3)*(1/2)=a by ring] at mix
  linarith only [mix,mul_lt_mul_of_pos_left l c,mul_le_mul_of_nonneg_left r.le d]

/-- At and above half a million, the true permutation mean lies below the
same prime-dependent envelope as in AT, throughout the upper band. -/
theorem awuHigh (hp : p.Prime) (hq : q.Prime) (pg : 3 ≤ p) (le : p ≤ q)
    (sz : 500000 ≤ 2*(p*q)) (qbig : 1582 ≤ q) (lo : 3/8 ≤ a) (hi : a ≤ 1/2) :
    atNull (2*(p*q)) a < atnFactor p*(↑(2*(p*q):ℕ):ℝ)^(1-3*a) :=
  awuInterpolate (by omega) (awuLeft hp hq pg le sz qbig) (awuRight hp hq pg le sz) lo hi

#print axioms awuInterpolate
#print axioms awuHigh

end Pairing.Work.Growth
