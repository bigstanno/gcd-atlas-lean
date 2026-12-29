import AOCost
noncomputable section
namespace Pairing.Work.Growth
open Finset
set_option maxHeartbeats 2000000
variable {r n : ℕ} {a : ℝ}

private def aoPairBase (j : Fin r × Fin r) :=
  (1/((j.1.val:ℝ)+1)) * (1/((j.2.val:ℝ)+1))

private theorem aoRowPowers (r : ℕ) (a : ℝ) :
    anX r a = ∑ j ∈ acPairs r, (aoPairBase j)^a := by
  rw [anX,ahQFin]
  refine sum_congr rfl fun j _ => ?_
  rw [aoPairBase,Real.mul_rpow (by positivity) (by positivity)]
  simp only [ahPower,Nat.cast_one]

/-- Expanding both ordered-pair sums gives powers with fixed positive bases. -/
private theorem aoTriple (n : ℕ) (a : ℝ) :
    aoNull n a / (n:ℝ)^a =
    (∑ d ∈ Icc 1 (n-1), ∑ i ∈ acPairs (n-1), ∑ j ∈ acPairs ((n-1)/d),
      (alB n i * aoPairBase j / (n:ℝ))^a) / ahPop n := by
  change (alY n a / ahPop n * ∑ d ∈ Icc 1 (n-1), anX ((n-1)/d) a) / (n:ℝ)^a = _
  rw [alYs,div_mul_eq_mul_div,div_right_comm,mul_sum,sum_div]
  congr 1
  refine sum_congr rfl fun d _ => ?_
  rw [aoRowPowers,sum_mul,sum_div]
  refine sum_congr rfl fun i _ => ?_
  rw [mul_sum,sum_div]
  refine sum_congr rfl fun j _ => ?_
  have bp := zero_le_one.trans (alBone i)
  have jp : 0 ≤ aoPairBase j := by unfold aoPairBase; positivity
  rw [Real.div_rpow (mul_nonneg bp jp) (Nat.cast_nonneg n),Real.mul_rpow bp jp]

private theorem aoPowerConvex {v : ℝ} (h : 0 < v) :
    ConvexOn ℝ Set.univ (fun a : ℝ => v^a) := by
  refine ⟨convex_univ,?_⟩
  intro a _ b _ c d pc pd he
  simp only [smul_eq_mul,Real.rpow_def_of_pos h]
  rw [show Real.log v * (c*a+d*b) = c*(Real.log v*a)+d*(Real.log v*b) by ring]
  exact convexOn_exp.2 (Set.mem_univ _) (Set.mem_univ _) pc pd he

theorem aoConvex (hn : 4 ≤ n) :
    ConvexOn ℝ Set.univ (fun a : ℝ => aoNull n a / (n:ℝ)^a) := by
  have np : 0 < n := by omega
  refine ⟨convex_univ,?_⟩
  intro a _ b _ c d pc pd he
  simp only [smul_eq_mul,aoTriple n,← mul_div_assoc,← add_div]
  apply div_le_div_of_nonneg_right _ (ahPopPos hn).le
  rw [mul_sum,mul_sum,← sum_add_distrib]
  refine sum_le_sum fun e _ => ?_
  rw [mul_sum,mul_sum,← sum_add_distrib]
  refine sum_le_sum fun i _ => ?_
  rw [mul_sum,mul_sum,← sum_add_distrib]
  refine sum_le_sum fun j _ => ?_
  have bp := zero_lt_one.trans_le (alBone i)
  have jp : 0 < aoPairBase j := by unfold aoPairBase; positivity
  exact (aoPowerConvex (div_pos (mul_pos bp jp) (show 0 < (n:ℝ) by positivity))).2
    (Set.mem_univ a) (Set.mem_univ b) pc pd he

theorem aoInterpolate (hn : 4 ≤ n)
    (l : 2*aoNull n (2/5) < 9*(n:ℝ)*(n:ℝ)^(2/5:ℝ))
    (r : 2*aoNull n (1/2) < 9*(n:ℝ)*(n:ℝ)^(1/2:ℝ))
    (lo : 2/5 ≤ a) (hi : a ≤ 1/2) :
    2*aoNull n a < 9*(n:ℝ)*(n:ℝ)^a := by
  rcases hi.eq_or_lt with e|lt
  · exact e.symm ▸ r
  have np : 0 < n := by omega
  have scale (t : ℝ) : 2*aoNull n t < 9*(n:ℝ)*(n:ℝ)^t ↔
      2*(aoNull n t / (n:ℝ)^t) < 9*(n:ℝ) := by
    rw [← mul_div_assoc,div_lt_iff₀ (by positivity)]
  rw [scale] at l r ⊢
  have c : 0 < 5-10*a := by linarith
  have d : 0 ≤ 10*a-4 := by linarith
  have mix := (aoConvex hn).2 (Set.mem_univ (2/5:ℝ)) (Set.mem_univ (1/2:ℝ)) c.le d (by ring)
  simp only [smul_eq_mul,show (5-10*a)*(2/5)+(10*a-4)*(1/2)=a by ring] at mix
  linarith only [mix,mul_lt_mul_of_pos_left l c,mul_le_mul_of_nonneg_left r.le d]

#print axioms aoConvex
#print axioms aoInterpolate
end Pairing.Work.Growth
