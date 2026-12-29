import AVLConv
noncomputable section
namespace Pairing.Work.Growth
open Finset
set_option maxHeartbeats 2400000
variable {n m d q : ℕ} {a : ℝ}

private theorem avlRad {u : ℝ} (hu : 0 ≤ u) (test : (d:ℝ) ≤ u^4) :
    (d:ℝ)^(2*(1/8:ℝ)) / (d:ℝ)^2 ≤ u / (d:ℝ)^2 := by
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  apply (pow_le_pow_iff_left₀ (by positivity : 0 ≤ (d:ℝ)^(2*(1/8:ℝ))) hu
    (by decide : (4:ℕ) ≠ 0)).mp
  rw [← Real.rpow_mul_natCast (Nat.cast_nonneg _)]
  norm_num
  exact test

private theorem avlEight :
    ∑ j ∈ Icc 1 (8:ℕ), (j:ℝ)^(2*(1/8:ℝ)) / (j:ℝ)^2 ≤ 17/10 := by
  have h1 := avlRad (d:=1) (u:=1000/1000) (by norm_num) (by norm_num)
  have h2 := avlRad (d:=2) (u:=1190/1000) (by norm_num) (by norm_num)
  have h3 := avlRad (d:=3) (u:=1317/1000) (by norm_num) (by norm_num)
  have h4 := avlRad (d:=4) (u:=1415/1000) (by norm_num) (by norm_num)
  have h5 := avlRad (d:=5) (u:=1496/1000) (by norm_num) (by norm_num)
  have h6 := avlRad (d:=6) (u:=1566/1000) (by norm_num) (by norm_num)
  have h7 := avlRad (d:=7) (u:=1627/1000) (by norm_num) (by norm_num)
  have h8 := avlRad (d:=8) (u:=1682/1000) (by norm_num) (by norm_num)
  have e : Icc 1 8 = ({1,2,3,4,5,6,7,8}:Finset ℕ) := by decide
  rw [e]
  norm_num at *
  linarith

theorem avlJordan (hm : 1 ≤ m) : ∑ d ∈ Icc 1 m, afJ (1/8) d / (d:ℝ)^2 ≤ 13/10 := by
  have h := avlSquareConv m 8 (by norm_num : (0:ℝ) < 1/8)
  have t := aoTail (m:=m*8) (by norm_num : (0:ℝ) < 1/8) (by norm_num) (by decide : 1 ≤ 8)
  have b : (47/10:ℝ) ≤ (↑(8:ℕ):ℝ)^(1-2*(1/8:ℝ)) := by
    apply (pow_le_pow_iff_left₀ (by norm_num : (0:ℝ) ≤ 47/10)
      (by positivity : 0 ≤ (↑(8:ℕ):ℝ)^(1-2*(1/8:ℝ))) (by decide : (4:ℕ) ≠ 0)).mp
    rw [← Real.rpow_mul_natCast (Nat.cast_nonneg _)]
    norm_num
  have upper : ∑ j ∈ Icc 1 (m*8), (j:ℝ)^(2*(1/8:ℝ)) / (j:ℝ)^2 ≤ 17/10+1/((1-2*(1/8))*(47/10)) := by
    have sub : Icc 1 (m*8) = Icc 1 8 ∪ Icc (8+1) (m*8) := by
      ext j
      rw [mem_union,mem_Icc,mem_Icc,mem_Icc]
      omega
    rw [sub,sum_union (by simp [Finset.disjoint_left]; omega)]
    exact add_le_add avlEight (t.trans
      (one_div_le_one_div_of_le (by norm_num) (mul_le_mul_of_nonneg_left b (by norm_num))))
  have e : Icc 1 8 = ({1,2,3,4,5,6,7,8}:Finset ℕ) := by decide
  have z := h.trans upper
  rw [e] at z
  norm_num at z
  linarith only [z]

theorem avlX (sz : 100000 ≤ n) :
    aeAvg (acPairs (n-1)) (fun i => Real.exp (aeX i / 8)) ≤ 17/10 := by
  let a := (1/8:ℝ)
  have ha : 0 < a := by norm_num [a]
  have hn : 4 ≤ n := by omega
  have np : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  have b : abLog (n-1) = Real.log n := by
    unfold abLog
    rw [Nat.sub_add_cancel (by omega)]
  have eq : Real.exp (a*(2*abLog (n-1))) = ((n:ℝ)^a)^2 := by
    rw [b,Real.rpow_def_of_pos np,← Real.exp_natCast_mul]
    congr 1
    push_cast
    ring
  have x (i : Fin (n-1) × Fin (n-1)) :
      Real.exp (aeX i/8) = ((n:ℝ)^a)^2 * aeW a i := by
    rw [show aeX i/8 = a*aeX i by unfold a; ring,
      aeX,mul_add,Real.exp_add,aeKernelExp,mul_comm,eq]; rfl
  have id : (∑ i ∈ acPairs (n-1), Real.exp (aeX i/8)) =
      ∑ d ∈ Icc 1 (n-1), afJ a d * ahQ n (ahX n d a) := by
    simp only [x,afEdge ha,ahQFin,mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun d _ => sum_congr rfl fun k _ => ?_
    rw [ahXeq,ahXeq,afMaskEq]
    ring
  rw [aeAvg,ahCard hn,id,div_le_iff₀ (ahPopPos hn)]
  apply le_of_mul_le_mul_left _ (show 0 < (1-a)^2 by norm_num [a])
  rw [mul_sum]
  have cost (d : ℕ) (hd : d ∈ Icc 1 (n-1)) :
      (1-a)^2 * (afJ a d * ahQ n (ahX n d a)) ≤
      afJ a d / (d:ℝ)^2 * (n:ℝ)^2 := by
    have dp := (mem_Icc.mp hd).1
    have t := ahXHi hn dp ha (by norm_num [a])
    rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
    linarith only [mul_le_mul_of_nonneg_left t (afJPos ha dp).le]
  refine (sum_le_sum cost).trans ?_
  rw [← sum_mul]
  have bound := mul_le_mul_of_nonneg_right (avlJordan (m:=n-1) (by omega)) (sq_nonneg (n:ℝ))
  refine bound.trans ?_
  have large : (100000:ℝ) ≤ n := by exact_mod_cast sz
  unfold a ahPop
  nlinarith only [large, sq_nonneg ((n:ℝ)-100000)]

#print axioms avlJordan
#print axioms avlX
end Pairing.Work.Growth

