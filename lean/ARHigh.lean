import APTransfer
import ARHighNull
import ARScore
noncomputable section
namespace Pairing.Work.Growth
open Finset
set_option maxHeartbeats 2400000
variable {p q n : ℕ} {a : ℝ} {K : Finset ℕ}

private theorem arCliquePoly {u : ℝ} (lo : 313/200 ≤ u) (hi : u ≤ 10) :
    17*u/23 ≤ (4*(u-1))*(4*(u-1)-1)/u^2 := by
  have up : 0 < u := by linarith
  rw [le_div_iff₀ (by positivity : 0 < u^2)]
  rcases le_total u 2 with h|h
  · have g := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 313/200) lo 2
    nlinarith only [lo,sq_nonneg (u-313/200), mul_nonneg (sub_nonneg.mpr g) (sub_nonneg.mpr h)]
  rcases le_total u 4 with i|i
  · nlinarith only [h,sq_nonneg (u-2),mul_nonneg (sq_nonneg u) (sub_nonneg.mpr i)]
  rcases le_total u 8 with j|j
  · nlinarith only [i,sq_nonneg (u-4),mul_nonneg (sq_nonneg u) (sub_nonneg.mpr j)]
  · nlinarith only [j,sq_nonneg (u-8),mul_nonneg (sq_nonneg u) (sub_nonneg.mpr hi)]

theorem arCliqueUpper {x y : ℝ} (big : 10^8-1 ≤ x) (h : 6 ≤ y) (sq : y^2 ≤ (100/49)*x)
    (lo : 3/8 ≤ a) (hi : a ≤ 1/2) :
    let u := y^(1/4:ℝ)
    let w := 4*(u-1)
    (36/5)*x^(1-3*a) ≤ (y^(6*a))⁻¹ * (y^(3/2:ℝ) * (w*(w-1))) := by
  intro u w
  have yp : 0 < y := by linarith
  have xp : 0 < x := by linarith
  have up : 0 < u := by unfold u; positivity
  have eq : u^4 = y := by
    unfold u
    rw [← Real.rpow_mul_natCast yp.le,show (1/4:ℝ)*(↑(4:ℕ):ℝ)=1 by norm_num,Real.rpow_one]
  have ul : 313/200 ≤ u := by
    apply (pow_le_pow_iff_left₀ (by norm_num : (0:ℝ) ≤ 313/200) up.le (by decide : (4:ℕ) ≠ 0)).mp
    rw [eq]
    linarith
  let t := 1-3*a
  have t0 : t ≤ -(1/8:ℝ) := by unfold t; linarith
  have tl : -(1/2:ℝ) ≤ t := by unfold t; linarith
  have sp : 0 < y^2 := by positivity
  have rel : (y^(6*a))⁻¹ * (y^(3/2:ℝ) * (w*(w-1))) =
      (y^2)^t * (w*(w-1)/u^2) := by
    have e : (y^(6*a))⁻¹ * (y^(3/2:ℝ)*u^2) = (y^2)^t := by
      unfold u t
      rw [← Real.rpow_neg yp.le,← Real.rpow_mul_natCast yp.le,← Real.rpow_add yp,
          ← Real.rpow_add yp,← Real.rpow_natCast_mul yp.le]
      congr 1
      push_cast
      ring
    rw [← e]
    field_simp
  rw [rel]
  change (36/5)*x^t ≤ _
  by_cases hy : 8192 ≤ y
  · have hu : 9 ≤ u := by
      apply (pow_le_pow_iff_left₀ (by norm_num : (0:ℝ) ≤ 9) up.le (by decide : (4:ℕ) ≠ 0)).mp
      rw [eq]
      linarith
    have cmp : (7/10)*x^t ≤ (y^2)^t := by
      refine le_trans ?_ (Real.rpow_le_rpow_of_nonpos sp sq (by linarith))
      rw [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 100/49) xp.le]
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      refine le_trans ?_ (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 100/49) tl)
      rw [Real.rpow_neg (by norm_num : (0:ℝ) ≤ 100/49),← Real.sqrt_eq_rpow,
        show (100/49:ℝ) = (10/7)^2 by norm_num,Real.sqrt_sq (by norm_num : (0:ℝ) ≤ 10/7)]
      norm_num
    have wlo : 72/7 ≤ w*(w-1)/u^2 := by
      rw [le_div_iff₀ (by positivity : 0 < u^2)]
      unfold w
      nlinarith only [hu,sq_nonneg (u-9)]
    linarith only [mul_le_mul cmp wlo (by norm_num) (by positivity)]
  · have hu : u ≤ 10 := by
      apply (pow_le_pow_iff_left₀ up.le (by norm_num : (0:ℝ) ≤ 10) (by decide : (4:ℕ) ≠ 0)).mp
      rw [eq]
      linarith
    have sm : y^2 ≤ x := by
      have yt : y ≤ 8192 := le_of_not_ge hy
      linarith [pow_le_pow_left₀ yp.le yt 2]
    have cmp := Real.rpow_le_rpow_of_exponent_le ((one_le_div sp).mpr sm) t0
    rw [Real.div_rpow xp.le sp.le, Real.rpow_neg (div_pos xp sp).le,Real.div_rpow xp.le sp.le,
        show (y^2)^(1/8:ℝ)=u by
          unfold u
          rw [← Real.rpow_natCast_mul yp.le,show (↑(2:ℕ):ℝ)*(1/8:ℝ)=1/4 by norm_num]] at cmp
    have z : 99/10 ≤ x^(1/8:ℝ) := by
      apply (pow_le_pow_iff_left₀ (by norm_num : (0:ℝ) ≤ 99/10)
        (by positivity : 0 ≤ x^(1/8:ℝ)) (by decide : (8:ℕ) ≠ 0)).mp
      rw [← Real.rpow_mul_natCast xp.le,show (1/8:ℝ)*(↑(8:ℕ):ℝ)=1 by norm_num,Real.rpow_one]
      linarith
    have wlo : (36/5)*u/(99/10) ≤ w*(w-1)/u^2 :=
      (show (36/5)*u/(99/10) ≤ 17*u/23 by linarith only [up]).trans (arCliquePoly ul hu)
    rw [inv_div] at cmp
    have cb : x^t / (y^2)^t ≤ u/(99/10) := cmp.trans (div_le_div_of_nonneg_left up.le (by norm_num) z)
    rw [div_le_iff₀ (by positivity)] at cb
    linarith only [cb,mul_le_mul_of_nonneg_left wlo (show 0 ≤ (y^2)^t by positivity)]

/-- Uniform coefficient on the observed clique for large family members. -/
theorem arClique (ks : K ⊆ Icc 1 (2*(p*q)-1)) (hq : q.Prime) (one : 1 ∈ K) (inc : q ∈ K)
    (pg : 3 ≤ p) (le : p ≤ q) (size : 10^8 ≤ 2*(p*q)) (lo : 3/8 ≤ a) (hi : a ≤ 1/2) :
    let n := 2*(p*q)
    (36/5)*((n:ℝ)-1)^(1-3*a) ≤ ∑ k ∈ acPairs (n-1), akWeight K a k * aeV a k := by
  intro n
  have t : (10:ℝ)^8 ≤ n := by exact_mod_cast size
  have sp : (0:ℝ) < (↑(2*p:ℕ):ℝ) := by positivity
  have sq : (↑(2*p:ℕ):ℝ)^2 ≤ (100/49)*((n:ℝ)-1) := by
    have g : (2*p)^2 ≤ 2*n := by
      unfold n
      nlinarith [Nat.mul_le_mul_left p le]
    linarith [show (↑(2*p:ℕ):ℝ)^2 ≤ 2*(n:ℝ) by exact_mod_cast g]
  refine le_trans ?_ (alhClique ks hq one inc pg le lo)
  rw [alhScale]
  have h : 6 ≤ 2*p := by omega
  refine (arCliqueUpper (by linarith : (10:ℝ)^8-1 ≤ (n:ℝ)-1) (by exact_mod_cast h : (6:ℝ) ≤ (↑(2*p:ℕ):ℝ)) sq lo hi).trans ?_
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (alhQ h) (by positivity)) (by positivity)

/-- Convert the observed lower bound to the n^(4a) normalization. -/
theorem arObserved (ks : K ⊆ Icc 1 (2*(p*q)-1)) (hq : q.Prime)
    (one : 1 ∈ K) (inc : q ∈ K) (pg : 3 ≤ p) (le : p ≤ q)
    (size : 10^8 ≤ 2*(p*q)) (lo : 3/8 ≤ a) (hi : a ≤ 1/2) :
    let n := 2*(p*q)
    (36/5)*(n:ℝ)*(n:ℝ)^a ≤ ((n:ℝ)^a)^4 *
      ∑ k ∈ acPairs (n-1), akWeight K a k * aeV a k := by
  intro n
  have t : (10:ℝ)^8 ≤ n := by exact_mod_cast size
  have np : (0:ℝ) < n := by linarith
  have u : (n:ℝ)^(1-3*a) ≤ ((n:ℝ)-1)^(1-3*a) :=
    Real.rpow_le_rpow_of_nonpos (by linarith) (by linarith) (by linarith)
  have obs := arClique ks hq one inc pg le size lo hi
  have b := (mul_le_mul_of_nonneg_left u (by norm_num : (0:ℝ) ≤ 36/5)).trans obs
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left b (show 0 ≤ ((n:ℝ)^a)^4 by positivity))
  rw [mul_left_comm _ (36/5:ℝ),← Real.rpow_mul_natCast np.le,← Real.rpow_add np,
    show a*(↑(4:ℕ):ℝ)+(1-3*a)=1+a by push_cast; ring, Real.rpow_add np,Real.rpow_one,mul_assoc]

open Board

/-- A single centering cost suffices for the full ordered-pair sum. -/
theorem arHigh (hp : p.Prime) (hq : q.Prime) (pg : 3 ≤ p) (le : p ≤ q)
    (size : 10^8 ≤ 2*(p*q)) (lo : 2/5 ≤ a) (hi : a ≤ 1/2) :
    1 < nScore a (2*(p*q)) := by
  have hn : 4 ≤ 2*(p*q) := by omega
  have ql := Nat.le_mul_of_pos_left q hp.pos
  have one : 1 ∈ Icc 1 (2*(p*q)-1) := mem_Icc.mpr (by omega)
  have inc : q ∈ Icc 1 (2*(p*q)-1) := mem_Icc.mpr (by omega)
  exact arScoreOfNull hn (by linarith) ((arHighNull hp hq pg le size lo hi).trans_le
    (arObserved Subset.rfl hq one inc pg le size (by linarith) hi))

#print axioms arCliqueUpper
#print axioms arClique
#print axioms arObserved
#print axioms arHigh
end Pairing.Work.Growth
