import Count03
import Classification03
open Atlas Arrival Filter Set
open scoped Topology
noncomputable section
namespace Study03
set_option maxHeartbeats 2400000

def T (n : ℕ) := cross (n-1) (V (n-1))
lemma halfSq {n : ℕ} (hn : 145≤n) (s : special n) :
    T n ≤ massV n ^ 2 - 1/4 := by
  unfold special at s
  have h : V (n-1) (n/2-1) = 1/2 := by
    rw [V,kernelValue,← castSize,← castSize,Nat.sub_add_cancel (by omega : 1≤n/2),
      Nat.sub_add_cancel (by omega : 1≤n),Nat.gcd_eq_left (show n/2 ∣ n from ⟨2,by omega⟩)]
    have e : (n:ℝ)=2*↑(n/2:ℕ) := by exact_mod_cast (show n=2*(n/2) by omega)
    rw [e]
    have : 0<n/2 := by omega
    field_simp
  apply sub_le_sub_left
  have w := Finset.single_le_sum (f:=fun i => (V (n-1) i)^2) (fun i _ => sq_nonneg _)
    (Finset.mem_range.mpr (by omega : n/2-1 < n-1))
  rw [h] at w
  linarith

def envelopeT (n : ℕ) := 9*logB n ^ 4 + 3*Real.sqrt n * logB n ^ 2
lemma Tbound {n : ℕ} (hn : 145≤n) (nr : ¬ rev n) :
    (ell n:ℝ)^2*T n ≤ envelopeT n := by
  have lp := logPos (show 1≤n by omega)
  have up : 0<part n := by have := partB hn;omega
  have nn := mul_nonneg (Nat.cast_nonneg (α:=ℝ) (ell n)) (mass_nn n)
  have aux (f : n%4≠0) : logB n*((ell n:ℝ)*(sigma (part n)-1)) ≤ 3/2*logB n ^ 2 := by
    have a := factorLog hn (ellOther hn f)
    have b : Real.log n ≤ logB n := by unfold logB;linarith
    nlinarith [mul_le_mul_of_nonneg_left a (by linarith : 0≤logB n)]
  unfold envelopeT
  by_cases sp : special n
  · have odd : part n%2=1 := by simp [part,sp];unfold special at sp;omega
    have e : 2*part n=n := by simp [part,sp];unfold special at sp;omega
    have nc : ¬ (part n).Prime := by
      intro h
      exact nr ⟨by omega,⟨part n,e.symm⟩,by simpa [part,sp] using h⟩
    have a : (ell n:ℝ) ≤ Real.sqrt n := by
      apply Real.le_sqrt_of_sq_le
      exact_mod_cast ((Nat.minFac_sq_le_self up nc).trans (partB hn).2)
    have d := massDouble up odd
    rw [e] at d
    have w : (ell n:ℝ)*massV n ≤ (ell n:ℝ)/2 + 3*logB n^2 := by
      nlinarith only [mul_le_mul_of_nonneg_left d (Nat.cast_nonneg (α:=ℝ) (ell n)),
        aux (by unfold special at sp;omega),sq_nonneg (logB n)]
    nlinarith only [pow_le_pow_left₀ nn w 2,mul_le_mul_of_nonneg_right a (sq_nonneg (logB n)),
      mul_le_mul_of_nonneg_left (halfSq hn sp) (sq_nonneg (ell n:ℝ))]
  · have d := massBase (by omega : 1≤n)
    have w : (ell n:ℝ)*massV n ≤ 3*logB n^2 := by
      by_cases f : n%4=0
      · rw [ellFour hn f]
        push_cast
        nlinarith [mul_le_mul_of_nonneg_left (sigma_le (by omega : 1≤n)) (by linarith : 0≤logB n)]
      · have b := aux f
        rw [show part n=n by simp [part,sp]] at b
        nlinarith only [mul_le_mul_of_nonneg_left d (Nat.cast_nonneg (α:=ℝ) (ell n)),b,sq_nonneg (logB n)]
    have b : T n ≤ massV n ^ 2 := sub_le_self _ (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    nlinarith only [pow_le_pow_left₀ nn w 2,mul_le_mul_of_nonneg_left b (sq_nonneg (ell n:ℝ)),
      mul_nonneg (Real.sqrt_nonneg (n:ℝ)) (sq_nonneg (logB n))]
#print axioms Tbound
end Study03
