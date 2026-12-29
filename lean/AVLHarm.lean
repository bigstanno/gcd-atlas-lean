import AVLConv
noncomputable section
namespace Pairing.Work.Growth
open Finset
set_option maxHeartbeats 2000000
variable {n m : ℕ} {a t : ℝ}

/-- Integrate from the second term, keeping the first exactly. -/
private theorem avlStep {x : ℝ} (hx : 0 < x) (ht : 0 < t) (tu : t ≤ 1) :
    1/x^t - 1/(x+1)^t ≤ t*(1/(x^t*x)) := by
  have h := rpow_one_add_le_one_add_mul_self (show (-1:ℝ) ≤ 1/x by linarith [show 0 ≤ 1/x by positivity]) ht.le tu
  rw [show 1+1/x=(x+1)/x by field_simp, Real.div_rpow (by positivity) hx.le] at h

  have z := Real.rpow_le_rpow hx.le (show x ≤ x+1 by linarith) ht.le
  field_simp at h ⊢
  linarith only [h,mul_le_mul_of_nonneg_left z ht.le]

theorem avlIntegral (hm : 1 ≤ m) (ht : 0 < t) (tu : t ≤ 1) :
    1/(2:ℝ)^t - 1/((m:ℝ)+1)^t ≤
      t * ((∑ k ∈ Icc 1 m, 1 / ((k:ℝ)^t*k))-1) := by
  induction m, hm using Nat.le_induction with
  | base => norm_num
  | succ m hm ih =>
    rw [sum_Icc_succ_top (by omega),Nat.cast_succ]
    linarith only [ih,avlStep (show 0 < (m:ℝ)+1 by positivity) ht tu]

theorem avlHarmonic (hn : 4 ≤ n) (up : n ≤ 5000000) (ha : 0 < a)
    (j : ℕ) (jp : 1 ≤ j) (cap : 2*a ≤ 1/(j:ℝ)) (u v k : ℕ)
    (test : u^j*2 ≤ v^j) (vp : 0 < v)
    {F : ℝ} (fp : 0 ≤ F)
    (budget : 1+16+(j:ℝ)*k*(7/10) ≤ F * (1+(j:ℝ)*((u:ℝ)/v - 1/2^k))) :
    (∑ d ∈ Icc 1 n, anRate d a / (d:ℝ)) ≤ F := by
  let m := 2^(j*k)
  have mp : 1 ≤ m := Nat.one_le_pow _ _ (by decide)
  have jp' : (1:ℝ) ≤ j := by exact_mod_cast jp
  have h := avlHarmConv (by omega : 1 ≤ n) mp ha
  have l : Real.log n ≤ 16 := by
    have u := Real.log_le_log (by positivity) (show (n:ℝ) ≤ 2^23 by
      exact_mod_cast (show n ≤ 2^23 by omega))
    rw [Real.log_pow] at u
    push_cast at u
    linarith only [u,Real.log_two_lt_d9]
  have g : Real.log m ≤ (j:ℝ)*k*(7/10) := by
    unfold m
    rw [Nat.cast_pow,Real.log_pow,Nat.cast_mul,Nat.cast_ofNat]
    exact mul_le_mul_of_nonneg_left (by linarith [Real.log_two_lt_d9]) (by positivity)
  let t := (1:ℝ)/j
  have tp : 0 < t := by unfold t; positivity
  have one : 1/(2:ℝ)^t ≥ (u:ℝ)/v := by
    rw [ge_iff_le,le_div_iff₀ (by positivity),div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
    apply (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by omega : j ≠ 0)).mp
    rw [mul_pow,← Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2),
      show t * j = 1 by unfold t; field_simp,Real.rpow_one,one_mul]
    exact_mod_cast test
  have two : 1/((m:ℝ)+1)^t ≤ 1/2^k := by
    apply one_div_le_one_div_of_le (by positivity)
    refine le_trans ?_ (Real.rpow_le_rpow (Nat.cast_nonneg m) (le_add_of_nonneg_right zero_le_one) tp.le)
    unfold m
    rw [Nat.cast_pow,Nat.cast_ofNat,← Real.rpow_natCast_mul (by norm_num : (0:ℝ) ≤ 2),
      show ((j*k:ℕ):ℝ)*t = k by unfold t; push_cast; field_simp,
      Real.rpow_natCast]
  let A := ∑ k ∈ Icc 1 m, 1 / ((k:ℝ)^(2*a)*k)
  have ai : 1+(j:ℝ)*((u:ℝ)/v - 1/2^k) ≤ A := by
    have p := (sub_le_sub one two).trans (avlIntegral mp tp ((div_le_one (by positivity)).mpr jp'))
    have i := mul_le_mul_of_nonneg_left p (Nat.cast_nonneg j)
    rw [← mul_assoc (j:ℝ) t _,show (j:ℝ)*t = 1 by unfold t; field_simp] at i
    refine le_trans (b:=∑ k ∈ Icc 1 m, 1 / ((k:ℝ)^t*k)) (by linarith only [i]) ?_
    refine sum_le_sum fun k hk => ?_
    have kp : 1 ≤ k := (mem_Icc.mp hk).1
    exact one_div_le_one_div_of_le (by positivity) (mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast kp) cap) (by positivity))
  have ap : 0 < A := sum_pos (fun k hk => by have : 1 ≤ k := (mem_Icc.mp hk).1; positivity)
    ⟨1,mem_Icc.mpr ⟨le_rfl,mp⟩⟩
  apply le_of_mul_le_mul_right _ ap
  exact h.trans ((add_le_add (add_le_add le_rfl l) g).trans
    (budget.trans (mul_le_mul_of_nonneg_left ai fp)))

#print axioms avlIntegral
#print axioms avlHarmonic
end Pairing.Work.Growth

