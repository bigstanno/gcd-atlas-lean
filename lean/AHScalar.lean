import AFFinal

noncomputable section
namespace Pairing.Work.Growth
open Finset Filter
open scoped Topology
set_option maxHeartbeats 1000000

/-- The complete divisor sum contains the Jordan term at d. -/
theorem ahJLe {d : ℕ} (hd : 1 ≤ d) {a : ℝ} (ha : 0 < a) :
    afJ a d ≤ (d:ℝ)^(2*a) := by
  rw [← afJSum ha hd]
  exact single_le_sum (f := afJ a)
    (fun i hi => (afJPos ha (Nat.pos_of_mem_divisors hi)).le)
    (Nat.mem_divisors.mpr ⟨dvd_refl _,by omega⟩)

private theorem ahHarmonic {n : ℕ} (hn : 1 ≤ n) :
    (∑ i ∈ Icc 1 n, (1:ℝ) / i) ≤ 1 + Real.log n := by
  induction n, hn using Nat.le_induction with
  | base => norm_num
  | succ n hn ih =>
    have hp : 0 < (n:ℝ) := by exact_mod_cast hn
    have hq : 0 < (n:ℝ)+1 := by positivity
    have h := Real.log_le_sub_one_of_pos (div_pos hp hq)
    rw [Real.log_div hp.ne' hq.ne'] at h
    have eq : (n:ℝ)/(n+1) + 1/(n+1) = 1 := by rw [← add_div,div_self hq.ne']
    rw [sum_Icc_succ_top (by omega),Nat.cast_succ]
    linarith only [ih,h,eq]

/-- The powers of d collapse to a reciprocal, uniformly in the exponent. -/
theorem ahHarmBound {n : ℕ} (hn : 4 ≤ n) (S : Finset ℕ)
    (hS : S ⊆ Finset.Icc 1 (n-1)) {a : ℝ} (ha : 0 < a) :
    (∑ d ∈ S, afJ a d / (d:ℝ)^2 * (d:ℝ)^(1-2*a)) ≤ 1+Real.log n := by
  have sub : S ⊆ Icc 1 n := fun i hi => by
    obtain ⟨h1,h2⟩ := mem_Icc.mp (hS hi)
    exact mem_Icc.mpr ⟨h1,by omega⟩
  refine le_trans ?_ (ahHarmonic (n:=n) (by omega))
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (f := fun d : ℕ => (1:ℝ) / d)
    sub (fun _ _ _ => by positivity))
  apply sum_le_sum
  intro d hd
  have dl := (mem_Icc.mp (sub hd)).1
  have dp : 0 < (d:ℝ) := by exact_mod_cast dl
  refine (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
    (ahJLe dl ha) (sq_nonneg (d:ℝ))) (Real.rpow_nonneg dp.le (1-2*a))).trans_eq ?_
  rw [div_mul_eq_mul_div,← Real.rpow_add dp,show 2*a+(1-2*a)=1 by ring,Real.rpow_one]
  field_simp

#print axioms ahJLe
#print axioms ahHarmBound

/-- This polynomial margin stays positive even at the lower endpoint. -/
private theorem ahDefect {a : ℝ} (lo : 1/2048 ≤ a) (hi : a ≤ 9/20) :
    (1-2*a)^2 ≤ (1-(1/2048)^2/10)*(1-a)^4 := by
  have h1 := pow_le_pow_left₀ (by norm_num) lo 2
  have h2 := mul_le_mul_of_nonneg_left
    (show 1/10 ≤ 2-4*a+a^2 by linarith [sq_nonneg a]) (sq_nonneg a)
  have h3 := pow_le_pow_left₀ (show 0 ≤ 1-a by linarith)
    (show 1-a ≤ 1 by linarith) 4
  linarith only [h1,h2,h3]

private theorem ahLimit :
    Tendsto (fun x : ℝ => (1-1/x)*(1-2/x)*(1-64*((1+Real.log x)/x^(1/10:ℝ))))
      atTop (𝓝 1) := by
  have h : Tendsto (fun x : ℝ => (1+Real.log x)/x^(1/10:ℝ)) atTop (𝓝 0) := by
    have t : Tendsto (fun x : ℝ => 1/x^(1/10:ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_rpow_atTop (by norm_num))
    have u := (isLittleO_log_rpow_atTop (by norm_num : (0:ℝ)<1/10)).tendsto_div_nhds_zero
    simpa only [Pi.div_apply,add_div,zero_add] using t.add u
  have e (c : ℝ) : Tendsto (fun x : ℝ => 1-c/x) atTop (𝓝 1) := by
    have z : Tendsto (fun x : ℝ => c/x) atTop (𝓝 0) := tendsto_const_nhds.div_atTop tendsto_id
    simpa only [sub_zero] using z.const_sub 1
  simpa only [mul_zero,sub_zero,mul_one] using
    ((e 1).mul (e 2)).mul ((h.const_mul 64).const_sub 1)

private theorem ahPenalty {a x : ℝ} (hx : 4 ≤ x) (hi : a ≤ 9/20) :
    64*x^(2*a)*(1+Real.log x)/x ≤ 64*((1+Real.log x)/x^(1/10:ℝ)) := by
  have xp : 0 < x := by linarith
  have x1 : 1 ≤ x := by linarith
  have l := Real.log_nonneg x1
  have h := Real.rpow_le_rpow_of_exponent_le x1
    (show 2*a ≤ 9/10 by linarith)
  refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left h (by norm_num : (0:ℝ) ≤ 64))
    (show 0 ≤ 1+Real.log x by linarith)) xp.le).trans_eq ?_
  rw [← mul_div_assoc,div_eq_div_iff (by positivity) (by positivity)]
  have t : x^(9/10:ℝ)*x^(1/10:ℝ) = x := by
    rw [← Real.rpow_add xp,show (9/10:ℝ)+1/10=1 by norm_num,Real.rpow_one]
  linear_combination 64*(1+Real.log x)*t

/-- Uniform domination on the entire closed interval of exponents. -/
theorem ahScalar : ∀ᶠ n : ℕ in atTop, ∀ a : ℝ, 1/2048 ≤ a → a ≤ 9/20 →
    (n:ℝ)^2 * (1-2*a)^2 < ((n:ℝ)-1)*((n:ℝ)-2) * (1-a)^4 *
      (1-64*((n:ℝ)^(2*a))*(1+Real.log n)/(n:ℝ)) := by
  have h := ahLimit.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [eventually_ge_atTop 4,
    h.eventually (lt_mem_nhds (show (1:ℝ)-(1/2048)^2/10 < 1 by norm_num))] with n hn hlim
  intro a lo hi
  have nx : (4:ℝ) ≤ n := by exact_mod_cast hn
  have np : (0:ℝ) < n := by linarith
  have ap : 0 < 1-a := by linarith
  change 1-(1/2048:ℝ)^2/10 <
    (1-1/(n:ℝ))*(1-2/(n:ℝ))*(1-64*((1+Real.log n)/(n:ℝ)^(1/10:ℝ))) at hlim
  have l := (ahDefect lo hi).trans_lt (mul_lt_mul_of_pos_right hlim (pow_pos ap 4))
  refine (mul_lt_mul_of_pos_left l (pow_pos np 2)).trans_le ?_
  have t : 0 ≤ ((n:ℝ)-1)*((n:ℝ)-2)*(1-a)^4 :=
    mul_nonneg (mul_nonneg (by linarith) (by linarith)) (by positivity)
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left
    (sub_le_sub (le_refl 1) (ahPenalty nx hi)) t)
  field_simp

#print axioms ahScalar
end Pairing.Work.Growth
