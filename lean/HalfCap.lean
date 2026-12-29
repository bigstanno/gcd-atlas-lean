import HalfMass
open Atlas Arrival Filter Set Study03
open scoped Topology
noncomputable section
namespace Halves
set_option maxHeartbeats 3200000

def e : ℝ := 1 / (2 * Real.sqrt 2)
def Ls (n : ℕ) := (ell n:ℝ)*Real.sqrt (ell n)
def S (n : ℕ) := Ls n * (massV n - if special n then e else 0)
def cap (n : ℕ) := (if special n then 9/2 else 3:ℝ)*(ell n:ℝ)*(sigma (part n)-1)
lemma eBounds : 0 < e ∧ e ≤ 1/2 ∧ e^2=1/8 := by
  have a : (1:ℝ) ≤ Real.sqrt 2 := Real.one_le_sqrt.mpr (by norm_num)
  unfold e
  refine ⟨by positivity,one_div_le_one_div_of_le (by norm_num) (by linarith),?_⟩
  rw [div_pow,mul_pow,Real.sq_sqrt (by norm_num)];norm_num
lemma tailTerm {d l : ℕ} (h : l≤d) (hd : 1≤d) :
    Real.sqrt l * term d ≤ 3*reci d := by
  have k := Real.sqrt_le_sqrt (Nat.cast_le.mpr h)
  have p : 0<(d:ℝ) := by positivity
  unfold term reci
  rw [← mul_div_assoc,div_le_iff₀ (by positivity)]
  refine le_trans (mul_le_mul_of_nonneg_left (sumHigh _) (Real.sqrt_nonneg _)) ?_
  field_simp
  linarith

lemma capBound {n : ℕ} (hn : 145≤n) : S n ≤ cap n := by
  have np : 0<n := by omega
  have one : 1 ∈ n.divisors := Nat.mem_divisors.mpr ⟨one_dvd _,by omega⟩
  have a := Finset.sum_erase_add _ term one
  have b := Finset.sum_erase_add _ reci one
  rw [show term 1=0 by simp [term,harmonic]] at a
  rw [show reci 1=1 by simp [reci]] at b
  have m := div_bound n
  unfold S Ls cap
  by_cases h : special n
  · have even : 2*part n=n := by simp [part,h];unfold special at h;omega
    have up : 0<part n := by omega
    have odd : part n%2=1 := by simp [part,h];unfold special at h;omega
    have two : 2 ∈ n.divisors.erase 1 :=
      Finset.mem_erase.mpr ⟨by decide,Nat.mem_divisors.mpr ⟨⟨part n,even.symm⟩,by omega⟩⟩
    let f := (n.divisors.erase 1).erase 2
    have u := Finset.sum_erase_add _ term two
    have v := Finset.sum_erase_add _ reci two
    rw [show term 2=e by norm_num [term,harmonic,e,Finset.sum_range_succ]] at u
    rw [show reci 2=1/2 by norm_num [reci]] at v
    have w := sigmaDouble up odd
    rw [even] at w
    have z : Real.sqrt (ell n) * ∑ d ∈ f, term d ≤ 3*∑ d ∈ f, reci d := by
      rw [Finset.mul_sum,Finset.mul_sum]
      refine Finset.sum_le_sum fun d hd => ?_
      obtain ⟨d2,hd'⟩ := Finset.mem_erase.mp hd
      obtain ⟨d1,hd''⟩ := Finset.mem_erase.mp hd'
      have dp := Nat.pos_of_mem_divisors hd''
      have dv := Nat.dvd_of_mem_divisors hd''
      rw [← even] at dv
      apply tailTerm _ dp
      by_cases dd : 2 ∣ d
      · obtain ⟨j,rfl⟩ := dd
        exact (Nat.minFac_le_of_dvd (by omega : 2≤j) ((Nat.dvd_of_mul_dvd_mul_left (by decide : 0<2)) dv)).trans (by omega)
      · have co : d.Coprime 2 := (Nat.prime_two.coprime_iff_not_dvd.mpr dd).symm
        exact Nat.minFac_le_of_dvd (by omega) (co.dvd_of_dvd_mul_left dv)
    rw [ite_eq_left h,ite_eq_left h]
    have y : massV n - e ≤ ∑ d ∈ f, term d := by unfold f;linarith
    have j : (∑ d ∈ f, reci d) ≤ 3/2*(sigma (part n)-1) := by
      unfold f;unfold sigma at w ⊢;linarith
    rw [mul_assoc]
    apply le_trans (mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left y (Real.sqrt_nonneg _)).trans z) (Nat.cast_nonneg (ell n)))
    nlinarith only [mul_le_mul_of_nonneg_left j (Nat.cast_nonneg (α:=ℝ) (ell n))]
  · have en : part n=n := ite_eq_right h
    have z : Real.sqrt (ell n) * ∑ d ∈ n.divisors.erase 1, term d ≤ 3*∑ d ∈ n.divisors.erase 1, reci d := by
      rw [Finset.mul_sum,Finset.mul_sum]
      refine Finset.sum_le_sum fun d hd => ?_
      obtain ⟨d1,hd'⟩ := Finset.mem_erase.mp hd
      have dp := Nat.pos_of_mem_divisors hd'
      apply tailTerm _ dp
      rw [ell,en]
      exact Nat.minFac_le_of_dvd (by omega) (Nat.dvd_of_mem_divisors hd')
    rw [ite_eq_right h,ite_eq_right h,en,sub_zero,mul_assoc]
    have y : massV n ≤ ∑ d ∈ n.divisors.erase 1, term d := by linarith
    apply le_trans (mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left y (Real.sqrt_nonneg _)).trans z) (Nat.cast_nonneg (ell n)))
    unfold sigma
    rw [← b,add_sub_cancel_right]
    exact le_of_eq (by ring)
end Halves
