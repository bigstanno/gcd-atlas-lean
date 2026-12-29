import ARHighB
noncomputable section
namespace Pairing.Work.Growth
open Finset
set_option maxHeartbeats 1800000
variable {n p q : ℕ} {a : ℝ}

private theorem arHighSix (hn : 4 ≤ n) : aoHighA n (2/5) ≤ 6 := by
  have eq : Icc 1 (n-1) = insert 1 (Icc 2 (n-1)) := by
    ext d
    rw [mem_insert,mem_Icc,mem_Icc]
    omega
  have h := aoTail (m:=n-1) (by norm_num : (0:ℝ)<2/5) (by norm_num) (by decide : 1 ≤ 1)
  rw [aoHighA,eq,sum_insert (by simp)]
  norm_num at h ⊢
  linarith only [h]

private theorem arHighLog (hn : 4 ≤ n) : aoHighA n (1/2) ≤ 1+Real.log n := by
  refine le_trans ?_ (aoHarmonic (show 1 ≤ n by omega))
  have sub : Icc 1 (n-1) ⊆ Icc 1 n := Icc_subset_Icc le_rfl (Nat.sub_le _ _)
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (f:=fun d : ℕ => (1:ℝ)/d)
    sub (fun _ _ _ => by positivity))
  refine sum_le_sum fun d hd => ?_
  have dp : 0 < d := (mem_Icc.mp hd).1
  rw [show (2:ℝ)*(1/2)=1 by norm_num, Real.rpow_one]
  exact le_of_eq (by field_simp)

private theorem arAB {A B : ℝ} (hn : 4 ≤ n) (ha : 0 < a)
    (u : aoHighA n a ≤ A) (v : ahB n a ≤ B) :
    (ahB n a)^2*aoHighA n a ≤ B^2*A := by
  have nn : 0 ≤ aoHighA n a := sum_nonneg fun _ _ => by positivity
  exact mul_le_mul (pow_le_pow_left₀ (zero_le_one.trans (ahBOne hn ha)) v 2) u nn
    (sq_nonneg _)

theorem arHighLeft (hp : p.Prime) (hq : q.Prime) (pg : 3 ≤ p) (le : p ≤ q)
    (size : 10^8 ≤ 2*(p*q)) :
    let n := 2*(p*q)
    (ahB n (2/5))^2*aoHighA n (2/5) <
      (36/5)*(999/1000)*(1-(2/5:ℝ))^4*(n:ℝ)^(3*(2/5:ℝ)-1) := by
  intro n
  have big : (10:ℝ)^8 ≤ n := by exact_mod_cast size
  have rt : 39 ≤ (n:ℝ)^(3*(2/5:ℝ)-1) := by
    apply (pow_le_pow_iff_left₀ (by norm_num : (0:ℝ) ≤ 39)
      (by positivity : 0 ≤ (n:ℝ)^(3*(2/5:ℝ)-1)) (by decide : (5:ℕ)≠0)).mp
    rw [← Real.rpow_mul_natCast (Nat.cast_nonneg n),
      show (3*(2/5:ℝ)-1)*(↑(5:ℕ):ℝ)=1 by norm_num, Real.rpow_one]
    exact le_trans (by norm_num) big
  have hn : 4 ≤ n := by unfold n; omega
  refine (arAB hn (by norm_num : (0:ℝ)<2/5) (arHighSix hn) (arHighB hp hq pg le size)).trans_lt ?_
  linarith only [rt]

theorem arHighRight (size : 10^8 ≤ n) (card : n.divisors.card ≤ 8) :
    (ahB n (1/2))^2*aoHighA n (1/2) <
      (36/5)*(999/1000)*(1-(1/2:ℝ))^4*(n:ℝ)^(3*(1/2:ℝ)-1) := by
  have big : (10:ℝ)^8 ≤ n := by exact_mod_cast size
  have np : (0:ℝ) < n := by linarith
  have rt : 10000 ≤ (n:ℝ)^(1/2:ℝ) := by
    rw [← Real.sqrt_eq_rpow]
    exact Real.le_sqrt_of_sq_le (le_trans (by norm_num) big)
  have hn : 4 ≤ n := by omega
  refine (arAB hn (by norm_num : (0:ℝ)<1/2) (arHighLog hn) (aoHalfB hn card)).trans_lt ?_
  have t := Real.log_le_sub_one_of_pos (by positivity : 0 < (n:ℝ)^(1/2:ℝ)/2^13)
  rw [Real.log_div (by positivity) (by positivity),Real.log_rpow np,Real.log_pow] at t
  push_cast at t
  rw [show 3*(1/2:ℝ)-1=1/2 by norm_num]
  linarith only [rt,t,Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]

theorem arNullEndpoint {C : ℝ} (cp : 0 ≤ C) (size : 3000 ≤ n) (ha : 0 < a) (hi : a ≤ 1/2)
    (bound : (ahB n a)^2*aoHighA n a <
      C*(999/1000)*(1-a)^4*(n:ℝ)^(3*a-1)) :
    aoNull n a < C*(n:ℝ)*(n:ℝ)^a := by
  have big : (3000:ℝ) ≤ n := by exact_mod_cast size
  have np : (0:ℝ) < n := by linarith
  have hn : 4 ≤ n := by omega
  have pop : 999/1000 * (n:ℝ)^2 ≤ ahPop n := by
    unfold ahPop
    nlinarith [mul_nonneg np.le (show 0 ≤ (n:ℝ)-3000 by linarith)]
  have eq : (n:ℝ)^2 * (n:ℝ)^(3*a-1) = (n:ℝ) * ((n:ℝ)^a)^3 := by
    rw [show 3*a-1 = a*↑(3:ℕ)-1 by push_cast; ring,Real.rpow_sub np,
      Real.rpow_one,Real.rpow_mul_natCast np.le]
    field_simp
  have prod := mul_le_mul_of_nonneg_left pop (show
    0 ≤ C*(1-a)^4*((n:ℝ)^2*(n:ℝ)^(3*a-1)) by positivity)
  have upper := aoNullUpper hn ha hi
  apply lt_of_mul_lt_mul_left _
    (show 0 ≤ ((n:ℝ)^a)^2 * (1-a)^4 * ahPop n from
      mul_nonneg (by positivity) (ahPopPos hn).le)
  calc
    _ ≤ (n:ℝ)^4 * (ahB n a)^2 * aoHighA n a := upper
    _ < C*(1-a)^4*((n:ℝ)^2*(n:ℝ)^(3*a-1))*(999/1000*(n:ℝ)^2) := by
      linarith only [mul_lt_mul_of_pos_left bound (pow_pos np 4)]
    _ ≤ _ := prod.trans_eq (by rw [eq]; ring)

/-- Interpolate the direct comparison with a constant after dividing by n^a. -/
theorem arInterpolate {u C : ℝ} (hn : 4 ≤ n)
    (l : aoNull n u < C*(n:ℝ)*(n:ℝ)^u)
    (r : aoNull n (1/2) < C*(n:ℝ)*(n:ℝ)^(1/2:ℝ))
    (lo : u ≤ a) (hi : a ≤ 1/2) :
    aoNull n a < C*(n:ℝ)*(n:ℝ)^a := by
  rcases hi.eq_or_lt with e|lt
  · exact e.symm ▸ r
  have np : 0 < n := by omega
  have scale (t : ℝ) : aoNull n t < C*(n:ℝ)*(n:ℝ)^t ↔
      aoNull n t / (n:ℝ)^t < C*(n:ℝ) := (div_lt_iff₀ (by positivity)).symm
  rw [scale] at l r ⊢
  let c := (1/2-a)/(1/2-u)
  let d := (a-u)/(1/2-u)
  have gap : 0 < 1/2-u := sub_pos.mpr (lo.trans_lt lt)
  have pc : 0 < c := div_pos (sub_pos.mpr lt) gap
  have pd : 0 ≤ d := div_nonneg (sub_nonneg.mpr lo) gap.le
  have total : c+d=1 := by
    unfold c d
    rw [← add_div,div_eq_iff gap.ne']
    ring
  have target : c*u+d*(1/2)=a := by
    unfold c d
    rw [div_mul_eq_mul_div,div_mul_eq_mul_div,← add_div,div_eq_iff gap.ne']
    ring
  have mix := (aoConvex hn).2 (Set.mem_univ u) (Set.mem_univ (1/2:ℝ)) pc.le pd total
  simp only [smul_eq_mul,target] at mix
  refine mix.trans_lt ((add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left l pc)
    (mul_le_mul_of_nonneg_left r.le pd)).trans_eq ?_)
  rw [← add_mul,total,one_mul]

/-- The full count-only null estimate, including both endpoints. -/
theorem arHighNull (hp : p.Prime) (hq : q.Prime) (pg : 3 ≤ p) (le : p ≤ q)
    (size : 10^8 ≤ 2*(p*q)) (lo : 2/5 ≤ a) (hi : a ≤ 1/2) :
    aoNull (2*(p*q)) a < (36/5)*(↑(2*(p*q):ℕ):ℝ)*((↑(2*(p*q):ℕ):ℝ)^a) := by
  exact arInterpolate (by omega)
    (arNullEndpoint (by norm_num) (by omega) (by norm_num) (by norm_num) (arHighLeft hp hq pg le size))
    (arNullEndpoint (by norm_num) (by omega) (by norm_num) le_rfl (arHighRight size (ahCount hp hq))) lo hi

#print axioms arHighLeft
#print axioms arHighRight
#print axioms arNullEndpoint
#print axioms arInterpolate
#print axioms arHighNull
end Pairing.Work.Growth
