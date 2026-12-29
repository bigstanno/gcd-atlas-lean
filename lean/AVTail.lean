import AVMBase
noncomputable section
namespace Pairing.Work.Growth
open Finset Board Filter
open scoped Topology
set_option maxHeartbeats 3000000
variable {m n p q : ℕ} {a : ℝ}
variable {k d : ℕ}
private theorem avtTailRatio {a : ℝ} {d : ℕ} (hd : 1 ≤ d) :
    (d:ℝ)^(2*a) / (d:ℝ) ≤ 1 / (d:ℝ)^(1-2*a) := by
  have dp : (0:ℝ) < d := by exact_mod_cast hd
  rw [div_le_div_iff₀ dp (by positivity)]
  apply le_of_eq
  rw [← Real.rpow_add dp,show 2*a+(1-2*a) = 1 by ring,Real.rpow_one,one_mul]

/-- A tangent at one controls the difference of two successive reciprocal powers. -/
private theorem avtTailStep {x t : ℝ} (hx : 0 < x) (tp : 0 < t) (tu : t ≤ 1) :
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

private theorem avtPartialTail {a : ℝ} {k m : ℕ} (ap : 0 < a) (au : 2*a < 1)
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
      refine (div_le_div_of_nonneg_right (avtTailRatio (a:=a) (Nat.succ_pos m)) (Nat.cast_nonneg _)).trans ?_
      rw [Nat.cast_succ]
      exact avtTailStep mp (by linarith) (by linarith)
    rw [sum_Icc_succ_top (by omega),Nat.cast_succ]
    rw [Nat.cast_succ] at term
    linarith only [term,ih]

/-- The divisors of d and the singleton 2d are disjoint inside the divisors of 2d. -/
private theorem avtDouble {R : ℝ} (ap : 0 < a) (rt : (1-R)*(2:ℝ)^(2*a) ≤ 1) (hd : 0 < d) :
    anRate (2*d) a ≤ R := by
  have dp : 0 < 2*d := by omega
  have apart : 2*d ∉ d.divisors := by
    intro h
    have := Nat.le_of_dvd hd (Nat.mem_divisors.mp h).1
    omega
  have sub : insert (2*d) d.divisors ⊆ (2*d).divisors := by
    intro e he
    refine Nat.mem_divisors.mpr ⟨?_,dp.ne'⟩
    rcases mem_insert.mp he with rfl|h
    · exact dvd_refl _
    · exact (Nat.mem_divisors.mp h).1.trans (dvd_mul_left _ _)
  have b := sum_le_sum_of_subset_of_nonneg (f:=afJ a) sub
    (fun e he _ => (afJPos ap (Nat.pos_of_mem_divisors he)).le)
  rw [sum_insert apart,afJSum ap hd,afJSum ap dp] at b
  rw [anRate,div_le_iff₀ (by positivity)]
  rw [Nat.cast_mul,Nat.cast_ofNat,Real.mul_rpow (by norm_num) (by positivity)] at b ⊢
  linarith only [b,mul_le_mul_of_nonneg_right rt (show 0 ≤ (d:ℝ)^(2*a) by positivity)]


private theorem avtPair (ha : 0 < a) (hi : a ≤ 2/5) (hd : 1 ≤ d) (ev : 2 ∣ d) :
    afJ a d / (d:ℝ)^2 + afJ a (d+1) / ((↑(d+1:ℕ)):ℝ)^2 ≤
      713/1000*((d:ℝ)^(2*a)/(d:ℝ)^2 + ((↑(d+1:ℕ)):ℝ)^(2*a)/((↑(d+1:ℕ)):ℝ)^2) := by
  have dp : (0:ℝ) < d := by exact_mod_cast hd
  have ep : (0:ℝ) < (↑(d+1:ℕ):ℝ) := by positivity
  have decay : ((↑(d+1:ℕ)):ℝ)^(2*a)/((↑(d+1:ℕ)):ℝ)^2 ≤ (d:ℝ)^(2*a)/(d:ℝ)^2 := by
    have z := Real.rpow_le_rpow_of_nonpos dp (show (d:ℝ) ≤ (↑(d+1:ℕ):ℝ) by simp)
      (show 2*a-2 ≤ 0 by linarith)
    rw [Real.rpow_sub ep, Real.rpow_sub dp,Real.rpow_two,Real.rpow_two] at z
    exact z
  have b : anRate d a ≤ 426/1000 := by
    obtain ⟨l,rfl⟩ := ev
    exact avtDouble ha (asmRate hi) (by omega)
  rw [anRate,div_le_iff₀ (by positivity)] at b
  have h := div_le_div_of_nonneg_right b (sq_nonneg (d:ℝ))
  rw [mul_div_assoc] at h
  linarith only [decay,h,div_le_div_of_nonneg_right (ahJLe (Nat.succ_pos d) ha)
    (sq_nonneg (↑(d+1:ℕ):ℝ))]

private theorem avtPairs (ha : 0 < a) (hi : a ≤ 2/5) (kp : 1 ≤ k) (ko : k%2=1) (l : ℕ) :
    ∑ i ∈ Icc (k+1) (k+2*l), afJ a i / (i:ℝ)^2 ≤
      713/1000 * ∑ i ∈ Icc (k+1) (k+2*l), (i:ℝ)^(2*a)/(i:ℝ)^2 := by
  induction l with
  | zero => simp
  | succ l ih =>
    have t := avtPair ha hi (show 1 ≤ k+2*l+1 by omega) (by omega)
    rw [show k+2*(l+1)=k+2*l+1+1 by omega,
        sum_Icc_succ_top (by omega),sum_Icc_succ_top (by omega),
        sum_Icc_succ_top (by omega),sum_Icc_succ_top (by omega)]
    linarith only [t,ih]

/-- Pair each even index with its successor and retain the finite endpoint. -/
theorem avtTail (ha : 0 < a) (hi : a ≤ 2/5) (kp : 1 ≤ k) (ko : k%2=1)
    (km : k ≤ m) (mo : m%2=1) :
    ∑ i ∈ Icc (k+1) m, afJ a i / (i:ℝ)^2 ≤
      713/1000 * (1 / ((1-2*a) * (k:ℝ)^(1-2*a)) -
        1 / ((1-2*a) * (m:ℝ)^(1-2*a))) := by
  have t := avtPairs ha hi kp ko ((m-k)/2)
  rw [show k+2*((m-k)/2)=m by omega] at t
  exact t.trans (mul_le_mul_of_nonneg_left (avtPartialTail ha (by linarith) kp km) (by norm_num))

#print axioms avtTail

end Pairing.Work.Growth
