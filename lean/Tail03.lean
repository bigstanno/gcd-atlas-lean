import Count03
open Atlas Arrival Filter Set
open scoped Topology
noncomputable section
namespace Study03
set_option maxHeartbeats 2400000

lemma tailGood {n : ℕ} (hn : 1000000 ≤ n) (nr : ¬rev n) : Good n := by
  obtain ⟨r,hr,eq,hl,hln⟩ := scaleExists hn
  have h4 := one_le_pow₀ hr (n:=4)
  have rp : 0<r := by linarith
  have np : 1≤n := by omega
  have big : 145≤n := by omega
  have nn := mul_nonneg (Nat.cast_nonneg (α:=ℝ) (ell n)) (mass_nn n)
  have up : 0<part n := by have := partB big;omega
  have lp : 0≤logB n := by linarith [logPos np]
  have aux (f : n%4≠0) :
      logB n*((ell n:ℝ)*(sigma (part n)-1)) ≤ 315*r^2 := by
    have b := factorLog big (ellOther big f)
    have d : (ell n:ℝ)*(sigma (part n)-1) ≤ 21*r := by linarith
    nlinarith only [mul_le_mul_of_nonneg_left d lp,mul_le_mul_of_nonneg_right hl rp.le]
  unfold Good
  by_cases sp : special n
  · rw [show mult n=3 by simp [mult,sp]]
    push_cast
    have odd : part n%2=1 := by simp [part,sp];unfold special at sp;omega
    have e : 2*part n=n := by simp [part,sp];unfold special at sp;omega
    have nc : ¬ (part n).Prime := by
      intro h
      apply nr
      exact ⟨by omega,⟨part n,e.symm⟩,by simpa [part,sp] using h⟩
    have m : 2*ell n^2 ≤ n := by have : ell n^2 ≤ part n := Nat.minFac_sq_le_self up nc;omega
    have a : 2*(ell n:ℝ)^2 ≤ n := by exact_mod_cast m
    have b : (ell n:ℝ) ≤ 710*r^2 := by nlinarith only [a,eq,h4,sq_nonneg r]
    have d := massDouble up odd
    rw [e] at d
    have w : (ell n:ℝ)*massV n ≤ 830*r^2 := by
      nlinarith only [mul_le_mul_of_nonneg_left d (Nat.cast_nonneg (α:=ℝ) (ell n)),b,
        aux (by unfold special at sp;omega),sq_nonneg r]
    nlinarith only [pow_le_pow_left₀ nn w 2,eq,h4]
  · rw [show mult n=1 by simp [mult,sp]]
    push_cast
    have d := massBase np
    have w : (ell n:ℝ)*massV n ≤ 450*r^2 := by
      by_cases f : n%4=0
      · rw [ellFour big f]
        push_cast
        nlinarith only [d,mul_le_mul_of_nonneg_left (sigma_le np) lp,lp,pow_le_pow_left₀ lp hl 2]
      · have b := aux f
        rw [show part n=n by simp [part,sp]] at b
        nlinarith only [mul_le_mul_of_nonneg_left d (Nat.cast_nonneg (α:=ℝ) (ell n)),b,sq_nonneg r]
    nlinarith only [pow_le_pow_left₀ nn w 2,eq,h4]
#print axioms tailGood
end Study03
