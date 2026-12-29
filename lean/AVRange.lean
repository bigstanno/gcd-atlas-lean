import AVSix
noncomputable section
namespace Pairing.Work.Growth
open Finset Board Filter
open scoped Topology
set_option maxHeartbeats 3000000
variable {m n p q : ℕ} {a : ℝ}

private theorem avxTailRatio {a : ℝ} {d : ℕ} (hd : 1 ≤ d) :
    (d:ℝ)^(2*a) / (d:ℝ) ≤ 1 / (d:ℝ)^(1-2*a) := by
  have dp : (0:ℝ) < d := by exact_mod_cast hd
  rw [div_le_div_iff₀ dp (by positivity)]
  apply le_of_eq
  rw [← Real.rpow_add dp,show 2*a+(1-2*a) = 1 by ring,Real.rpow_one,one_mul]

/-- A tangent at one controls the difference of two successive reciprocal powers. -/
private theorem avxTailStep {x t : ℝ} (hx : 0 < x) (tp : 0 < t) (tu : t ≤ 1) :
    (1/(x+1)^t)/(x+1) ≤ 1/(t*x^t) - 1/(t*(x+1)^t) := by
  have xp : 0 < x+1 := by positivity
  have h : -1 ≤ -(1 / (x+1)) :=
    neg_le_neg ((div_le_one xp).mpr (by linarith))
  have y := rpow_one_add_le_one_add_mul_self h tp.le tu
  rw [show 1+ -(1/(x+1)) = x/(x+1) by field_simp; ring, Real.div_rpow hx.le xp.le] at y
  have z := mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow hx.le (show x ≤ x+1 by linarith) tp.le) tp.le
  field_simp at y ⊢
  linarith only [y,z]

private theorem avxPartialTail {a : ℝ} {k m : ℕ} (ap : 0 < a) (au : 2*a < 1)
    (kp : 1 ≤ k) (km : k ≤ m) :
    ∑ d ∈ Icc (k+1) m, (d:ℝ)^(2*a) / (d:ℝ)^2 ≤
      1 / ((1-2*a) * (k:ℝ)^(1-2*a)) - 1 / ((1-2*a) * (m:ℝ)^(1-2*a)) := by
  induction m, km using Nat.le_induction with
  | base => simp
  | succ m hm ih =>
    have mp : (0:ℝ) < m := by exact_mod_cast kp.trans hm
    have term : (↑(m+1:ℕ):ℝ)^(2*a) / (↑(m+1:ℕ):ℝ)^2 ≤
        1 / ((1-2*a) * (m:ℝ)^(1-2*a)) - 1 / ((1-2*a) * ((m:ℝ)+1)^(1-2*a)) := by
      rw [sq, ← div_div]
      refine (div_le_div_of_nonneg_right (avxTailRatio (a:=a) (Nat.succ_pos m)) (Nat.cast_nonneg _)).trans ?_
      rw [Nat.cast_succ]
      exact avxTailStep mp (by linarith) (by linarith)
    rw [sum_Icc_succ_top (by omega),Nat.cast_succ]
    rw [Nat.cast_succ] at term
    linarith only [term,ih]


private theorem avxSum (hn : 4 ≤ n) (cap : n ≤ 150000) : aoHighA n (9/20) ≤ 81/10 := by
  have eq : Icc 1 (n-1) = insert 1 (Icc 2 (n-1)) := by
    ext d
    rw [mem_insert,mem_Icc,mem_Icc]
    omega
  have h := avxPartialTail (m:=n-1) (by norm_num : (0:ℝ)<9/20) (by norm_num)
    (by decide : 1 ≤ 1) (by omega)
  have size : (1:ℝ) ≤ (↑(n-1:ℕ):ℝ) := by exact_mod_cast (show 1 ≤ n-1 by omega)
  have high : (↑(n-1:ℕ):ℝ) ≤ 150000 := by exact_mod_cast (show n-1 ≤ 150000 by omega)
  have y := avmCap (Nat.cast_nonneg _) size (by norm_num : (0:ℝ) ≤ 17/5) (by decide : 0 < 10)
    (i:=1) (by rw [pow_one]; exact high.trans (by norm_num))
    (by norm_num : 1-2*(9/20) ≤ (↑(1:ℕ):ℝ)/↑(10:ℕ))
  have u : 29/10 ≤ 1 / ((1-2*(9/20:ℝ)) * (↑(n-1:ℕ):ℝ)^(1-2*(9/20:ℝ))) := by
    have zp := zero_lt_one.trans_le size
    rw [le_div_iff₀ (mul_pos (by norm_num) (by positivity))]
    linarith only [y]
  rw [aoHighA,eq,sum_insert (by simp)]
  norm_num at h u ⊢
  linarith only [h,u]
private theorem avxAB {A B : ℝ} (hn : 4 ≤ n) (ha : 0 < a)
    (u : aoHighA n a ≤ A) (v : ahB n a ≤ B) :
    (ahB n a)^2*aoHighA n a ≤ B^2*A := by
  have nn : 0 ≤ aoHighA n a := sum_nonneg fun _ _ => by positivity
  exact mul_le_mul (pow_le_pow_left₀ (zero_le_one.trans (ahBOne hn ha)) v 2) u nn
    (sq_nonneg _)


private theorem avxLeft (hq : q.Prime) (big : 1582 ≤ q) (cap : 6*q ≤ 150000) :
    let n := 6*q
    aoNull n (9/20) < 42*(n:ℝ)*(n:ℝ)^(9/20:ℝ) := by
  intro n
  have size : 9492 ≤ n := by unfold n; omega
  have sz : (9492:ℝ) ≤ n := by exact_mod_cast size
  have qh : (1582:ℝ) ≤ q := by exact_mod_cast big
  have inf := avmInflate (h:=37/25) (by norm_num : (0:ℝ)<9/20) hq (by omega) (by
    have rt := amRoot (by linarith : (1:ℝ) ≤ q) (by norm_num : (0:ℝ) ≤ 25/12)
      1 10 (by decide) (by norm_num; linarith) (by norm_num : (↑(1:ℕ):ℝ)/↑(10:ℕ) ≤ 1-2*(9/20))
    linarith only [rt])
  have two : (2:ℝ)^(2*(9/20:ℝ)) ≤ 187/100 := by
    apply (pow_le_pow_iff_left₀ (by positivity) (by norm_num) (by decide : (10:ℕ) ≠ 0)).mp
    rw [← Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2)]
    norm_num
  have three : (3:ℝ)^(2*(9/20:ℝ)) ≤ 269/100 := by
    apply (pow_le_pow_iff_left₀ (by positivity) (by norm_num) (by decide : (10:ℕ) ≠ 0)).mp
    rw [← Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 3)]
    norm_num
  have ub : ahB n (9/20) ≤ 10/3 := by
    rw [avmSix (by norm_num)] at inf
    unfold n
    linarith only [inf,two,three,mul_le_mul two three (by positivity) (by norm_num)]
  have rt := amRoot (by linarith : (1:ℝ) ≤ n) (by norm_num : (0:ℝ) ≤ 24)
      7 20 (by decide) (le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) sz 7)) (by norm_num : (↑(7:ℕ):ℝ)/↑(20:ℕ) ≤ 3*(9/20)-1)
  refine arNullEndpoint (by norm_num) (by omega) (by norm_num) (by norm_num)
    ((avxAB (by omega) (by norm_num) (avxSum (by omega) cap) ub).trans_lt ?_)
  linarith only [rt]

private theorem avxScale {C y : ℝ} (hn : 4 ≤ n) (ap : 0 < a)
    (bound : aoNull n a < C*(n:ℝ)*(n:ℝ)^a) (cost : C ≤ y*(n:ℝ)^(3*a-1)) :
    atNull n a < y := by
  have np : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  apply lt_of_mul_lt_mul_left _ (show 0 ≤ ((n:ℝ)^a)^4 by positivity)
  refine ((atCost hn ap).trans_lt bound).trans_le ?_
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right cost np.le)
    (by positivity : 0 ≤ (n:ℝ)^a)).trans_eq ?_
  rw [mul_assoc y, ← Real.rpow_add_one np.ne', mul_assoc, ← Real.rpow_add np,
    ← Real.rpow_mul_natCast np.le,show 3*a-1+1+a = a*(↑(4:ℕ):ℝ) by push_cast; ring,mul_comm]

theorem avxLower (hq : q.Prime) (big : 1582 ≤ q) (lo : 9/20 ≤ a) (hi : a ≤ 1/2) :
    1 < nScore a (2*(3*q)) := by
  rcases le_or_gt 25000 q with b|b
  · exact avuUpper hq b (by linarith) hi
  refine atOfCore Nat.prime_three.pos hq.pos (by omega) ?_
  rw [← mul_assoc]
  refine ((atdOld (6*q) lo).trans_lt ?_).trans_le (avxFloor hi)
  apply avxScale (by omega) (by norm_num) (avxLeft hq big (by omega))
  have sz : (9492:ℝ) ≤ (↑(6*q:ℕ):ℝ) := by exact_mod_cast (show 9492 ≤ 6*q by omega)
  have rt := amRoot (by linarith : (1:ℝ) ≤ (↑(6*q:ℕ):ℝ)) (by norm_num : (0:ℝ) ≤ 24)
    7 20 (by decide) (le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) sz 7))
    (by norm_num : (↑(7:ℕ):ℝ)/↑(20:ℕ) ≤ 3*(9/20)-1)
  linarith only [rt]

def avRemaining : Prop :=
  ∀ q ∈ (atgQs 3).filter (fun q => 6*q < 150000),
    ∀ a : ℝ, 1/512 < a → a < 9/20 → 1 < nScore a (2*(3*q))

theorem avxRemaining : atgFixed 3 ↔ avRemaining := by
  constructor
  · intro f q h a l u
    exact f q (mem_filter.mp h).1 a l (by linarith)
  intro f q h a l u
  obtain ⟨hq,_,big,_⟩ := (atgQMem le_rfl).mp h
  rcases le_or_gt 25000 q with b|b
  · exact avBelow hq b (by linarith) u.le
  rcases lt_or_ge a (9/20) with z|z
  · exact f q (mem_filter.mpr ⟨h,by omega⟩) a l z
  exact avxLower hq big z u.le

private theorem avxHighLog (hn : 4 ≤ n) : aoHighA n (1/2) ≤ 1+Real.log n := by
  refine le_trans ?_ (aoHarmonic (show 1 ≤ n by omega))
  have sub : Icc 1 (n-1) ⊆ Icc 1 n := Icc_subset_Icc le_rfl (Nat.sub_le _ _)
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (f:=fun d : ℕ => (1:ℝ)/d)
    sub (fun _ _ _ => by positivity))
  refine sum_le_sum fun d hd => ?_
  have dp : 0 < d := (mem_Icc.mp hd).1
  rw [show (2:ℝ)*(1/2)=1 by norm_num, Real.rpow_one]
  exact le_of_eq (by field_simp)

private theorem avxRight (hq : q.Prime) (big : 25000 ≤ q) :
    let n := 6*q
    aoNull n (1/2) < 24*(n:ℝ)*(n:ℝ)^(1/2:ℝ) := by
  intro n
  have size : 150000 ≤ n := by unfold n; omega
  have sz : (150000:ℝ) ≤ n := by exact_mod_cast size
  have np : (0:ℝ) < n := by linarith
  have inf := avmInflate (h:=2) (by norm_num : (0:ℝ)<1/2) hq (by omega) (by norm_num)
  have ub : ahB n (1/2) ≤ 5 := by
    rw [avmSix (by norm_num)] at inf
    norm_num at inf
    exact inf
  have rt : 380 ≤ (n:ℝ)^(1/2:ℝ) := by
    rw [← Real.sqrt_eq_rpow]
    exact Real.le_sqrt_of_sq_le (le_trans (by norm_num) sz)
  have t := Real.log_le_sub_one_of_pos (by positivity : 0 < (n:ℝ)^(1/2:ℝ)/2^9)
  rw [Real.log_div (by positivity) (by positivity),Real.log_rpow np,Real.log_pow] at t
  push_cast at t
  refine arNullEndpoint (by norm_num) (by omega) (by norm_num) le_rfl
    ((avxAB (by omega) (by norm_num) (avxHighLog (by omega)) ub).trans_lt ?_)
  rw [show 3*(1/2:ℝ)-1=1/2 by norm_num]
  linarith only [rt,t,Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]


theorem avxOne (hq : q.Prime) (big : 25000 ≤ q) : 0 < atGap q 1 := by
  rw [atGap,← Nat.mul_assoc,sub_pos]
  refine ((atdOld (6*q) (by norm_num : (1/2:ℝ) ≤ 1)).trans_lt ?_).trans_le
    (show 1/5 ≤ atObs 6 1 by rw [avxSix]; norm_num)
  apply avxScale (by omega) (by norm_num) (avxRight hq big)
  have sz : (150000:ℝ) ≤ (↑(6*q:ℕ):ℝ) := by exact_mod_cast (show 150000 ≤ 6*q by omega)
  have rt := amRoot (by linarith : (1:ℝ) ≤ (↑(6*q:ℕ):ℝ)) (by norm_num : (0:ℝ) ≤ 380)
    1 2 (by decide) (by rw [pow_one]; exact le_trans (by norm_num) sz)
    (by norm_num : (↑(1:ℕ):ℝ)/↑(2:ℕ) ≤ 3*(1/2)-1)
  linarith only [rt]

/-- The restricted test ties at least twice. The original test remains
strictly above one at both, then reaches its sole positive tie beyond two. -/
theorem avxContrast (hq : q.Prime) (big : 25000 ≤ q) :
    let n := 2*(3*q)
    ∃ u w v : ℝ, 1/4 < u ∧ u < 99/200 ∧ 1 < w ∧ w < v ∧ 2 < v ∧
      atGap q u = 0 ∧ atGap q w = 0 ∧ atGap q v < 0 ∧
      1 < nScore u n ∧ 1 < nScore w n ∧ nScore v n = 1 ∧
      (∀ a : ℝ, 0 < a → a < v → 1 < nScore a n) ∧
      (∀ a : ℝ, v < a → nScore a n < 1) ∧
      StrictAntiOn (fun a => nScore a n) (Set.Ici v) := by
  intro n
  obtain ⟨v,_,tie,pre,post,anti⟩ := avShape hq big
  have gap := avxOne hq big
  have one := atOfCore Nat.prime_three.pos hq.pos (by omega) (sub_pos.mp gap)
  have v1 : 1 < v := by
    rcases lt_trichotomy 1 v with lt|eq|gt
    · exact lt
    · exact False.elim (one.ne' (eq.symm ▸ tie))
    · exact False.elim (one.not_ge (post 1 gt).le)
  have v2 : 2 < v := by
    by_contra! h
    have bd := avsEscapeAt Nat.prime_three hq le_rfl (by omega) v1.le tie
    have eq := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 3) h
    rw [Real.rpow_two] at eq
    push_cast at bd
    linarith only [bd,eq,show (25000:ℝ) ≤ q by exact_mod_cast big]
  have endgap := atGapAtTie (by omega : 2 ≤ q) tie
  obtain ⟨_,_,⟨u,ul,ue⟩,_⟩ := atTwoTies hq (by omega)
  obtain ⟨w,wl,we⟩ := intermediate_value_Ioo' v1.le (atContinuous q).continuousOn
      (show 0 ∈ Set.Ioo (atGap q v) (atGap q 1) from ⟨endgap,gap⟩)
  exact ⟨u,w,v,ul.1,ul.2,wl.1,wl.2,v2,ue,we,endgap,pre u (by linarith [ul.1])
    (by linarith [ul.2]),pre w (by linarith [wl.1]) wl.2,tie,pre,post,anti⟩

#print axioms avxLower
#print axioms avxRemaining
#print axioms avxOne
#print axioms avxContrast

end Pairing.Work.Growth
