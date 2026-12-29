import Limits
open Atlas Arrival Filter Set
open scoped Topology
noncomputable section
namespace Study03
set_option maxHeartbeats 2400000
-- Extend just the absolutely convergent series arguments of Studies 12/14 to s=1.
lemma oddEndpoint {s : ℝ} (hs : 1/2 < s) :
    HasSum (fun p : P => oddPair (2*s) p.val) (ratio s) := by
  have a := hs
  have t : 1 < 2*s := by linarith
  have r : 1 < 4*s := by linarith
  have h := oddSum t
  have nn : 0 ≤ oddN (2*s) := by
    intro i; simp only [Pi.zero_apply,oddN,powN]; split <;> positivity
  unfold ratio
  rw [sq,neg_mul,neg_mul]
  apply primitiveSum (h.mul h (h.summable.mul_of_nonneg h.summable nn nn)) (oddSum r)
  · exact mul_pos (sub_pos.mpr (Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)))
      (zero_lt_one.trans_le (zeta_bounds r).1)
  intro d p
  have par (i : ℕ) : dil d i % 2 = 0 ↔ d%2 = 0 ∧ i%2 = 0 := by
    have h := Nat.odd_mul (m := d+1) (n := i+1)
    rw [← dil_succ] at h
    simp only [Nat.odd_iff] at h
    omega
  simp only [scale,oddN,par,powDil]
  split_ifs <;> simp_all only [and_self, and_false, false_and, not_true_eq_false,
    not_false_eq_true, zero_mul, mul_zero]
  (unfold powN; rw [show -(4*s) = -(2*s)+ -(2*s) by ring,
    Real.rpow_add (by positivity : (0:ℝ)<d+1)]; ring)

lemma allEndpoint {s : ℝ} (hs : 1/2 < s) :
    HasSum (fun p : P => both (2*s) p.val) (R s) := by
  have a := hs
  have h : HasSum (fun i => powN i (2*s)) (zetaPos (2*s)) :=
    (seriesSum (show 1<2*s by linarith)).hasSum
  have nn : 0 ≤ fun i => powN i (2*s) := fun i => (pos i _).le
  have t : 1 < 4*s := by linarith
  unfold R
  rw [sq]
  apply primitiveSum (f := both (2*s)) (w := fun i => powN i (4*s)) (h.mul h (h.summable.mul_of_nonneg h.summable nn nn))
    (seriesSum t).hasSum (zero_lt_one.trans_le (zeta_bounds t).1)
  intro d p
  simp only [both,scale,powDil]
  have e := square (2*s) d
  rw [show 2*(2*s)=4*s by ring] at e
  change _ = _ * powN d (4*s)
  rw [← e]; ring


lemma fullEndpoint {s : ℝ} (hs : 1/2 < s) : HasSum (full s) (total s) := by
  have a := hs
  have t : 1 < 2*s := by linarith
  have oz : HasSum (oddN (2*s)) ((1-u2 s)*zetaPos (2*s)) := by
    simpa only [u2,neg_mul] using oddSum t
  have z : HasSum (fun i => powN i (2*s)) (zetaPos (2*s)) := (seriesSum t).hasSum
  let F := full s ∘ splitPair
  let row (p : P) := (weight s * both (2*s) p.val + (1-weight s)*oddPair (2*s) p.val)*
    ((1-u2 s)*zetaPos (2*s)) + weight s ^ 2 * both (2*s) p.val *
    (zetaPos (2*s)-(1-u2 s)*zetaPos (2*s))
  have rows (p : P) : HasSum (fun d => F (p,d)) (row p) := by
    apply ((oz.mul_left _).add ((z.sub oz).mul_left _)).congr_fun
    exact fullDil s p
  have ht : HasSum row (total s) :=
    ((((allEndpoint hs).mul_left _).add ((oddEndpoint hs).mul_left _)).mul_right _).add
      (((allEndpoint hs).mul_left _).mul_right _)
  have nn : 0 ≤ F := by
    intro p
    change 0 ≤ full s (splitPair p)
    unfold full w par weight geom powN
    split_ifs <;> positivity
  have sm := (summable_prod_of_nonneg nn).2
    ⟨fun p => (rows p).summable,by simp_rw [fun p => (rows p).tsum_eq]; exact ht.summable⟩
  apply splitPair.hasSum_iff.mp
  rw [← (sm.hasSum.prod_fiberwise rows).unique ht]
  exact sm.hasSum

lemma wEndpoint {s : ℝ} (hs : 1/2 < s) :
    Tendsto (sumTo (w s)) atTop (𝓝 (zetaPos (2*s) + (weight s-1)*u2 s*zetaPos (2*s))) := by
  have t : 1 < 2*s := by linarith [hs]
  have z : Tendsto (harmonic (2*s)) atTop (𝓝 (zetaPos (2*s))) := (seriesSum t).hasSum.tendsto_sum_nat
  apply ((z.comp topM).add (z.const_mul ((weight s-1)*u2 s))).congr'
  filter_upwards with q
  unfold w par
  simpa only [Function.comp_apply,u2,neg_mul] using (paritySum (2*s) (weight s) q).symm


lemma diagEndpoint {s : ℝ} (hs : 1/2 < s) :
    Tendsto (sumTo (diag s)) atTop (𝓝 (diagVal s)) := by
  have t : 1 < 2*s := by linarith [hs]
  have z : Tendsto (harmonic (2*s)) atTop (𝓝 (zetaPos (2*s))) := (seriesSum t).hasSum.tendsto_sum_nat
  apply ((z.comp topM).add (z.const_mul ((weight s^2-1)*u2 s))).congr'
  filter_upwards with q
  have e (i : ℕ) : diag s i = (if i%2=0 then 1 else weight s^2)*powN i (2*s) := by
    rw [diag,base,mul_pow,square,par]; split <;> simp
  unfold sumTo
  simp_rw [e]
  simpa only [sumTo,Function.comp_apply,u2,neg_mul] using (paritySum (2*s) (weight s^2) q).symm



#print axioms fullEndpoint
#print axioms wEndpoint
#print axioms diagEndpoint
end Study03
