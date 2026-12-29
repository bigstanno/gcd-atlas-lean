import HalfGood
import Count03
open Atlas Arrival Filter Set Study03
open scoped Topology
noncomputable section
namespace Halves
set_option maxHeartbeats 3200000

lemma sparse {n : ℕ} (hn : 145 ≤ n) (hl : 3 ≤ ell n) (k : (part n).primeFactors.card ≤ 2) :
    (ell n:ℝ)*(sigma (part n)-1) ≤ 3 := by
  let s := (part n).primeFactors
  have up := partB hn
  have u : 0<part n := by omega
  have m : ∀ p ∈ s, ell n ≤ p := fun p hp =>
    Nat.minFac_le_of_dvd (Nat.prime_of_mem_primeFactors hp).two_le (Nat.dvd_of_mem_primeFactors hp)
  have b := (sigmaBound u).trans (telesc s (by omega : 2 ≤ ell n) m)
  have l : (3:ℝ) ≤ ell n := by exact_mod_cast hl
  have kl : (s.card:ℝ) ≤ 2 := by exact_mod_cast k
  have d : 0 < (ell n:ℝ)-1 := by linarith
  field_simp at b
  nlinarith only [l,b,kl,mul_le_mul_of_nonneg_right (show sigma (part n)-1 ≤ 1 by
    nlinarith [mul_le_mul_of_nonneg_left l (show 0 ≤ sigma (part n) by linarith [sigmaOne u])]) (show (0:ℝ)≤1 by norm_num)]
lemma cardSmall {n : ℕ} (hn : 145≤n) (hl : 3 ≤ ell n) (h : n < ell n^3) :
    (part n).primeFactors.card ≤ 2 := by
  let s := (part n).primeFactors
  have up := partB hn
  have u : 0<part n := by omega
  have m : ∀ p ∈ s, ell n ≤ p := fun p hp =>
    Nat.minFac_le_of_dvd (Nat.prime_of_mem_primeFactors hp).two_le (Nat.dvd_of_mem_primeFactors hp)
  have card : ell n^s.card ≤ n := by
    apply le_trans _ ((Nat.le_of_dvd u (Nat.prod_primeFactors_dvd _)).trans up.2)
    rw [← Finset.prod_const]
    exact Finset.prod_le_prod fun p hp => m p hp
  by_contra! bad
  exact (not_le.mpr h) ((Nat.pow_le_pow_right (by omega : 0<ell n) (show 3 ≤ s.card from bad)).trans card)
lemma tailGood {n : ℕ} (hn : 1000000 ≤ n) (nr : ¬rev n) : Good n := by
  obtain ⟨r,hr,eq,hl,hln⟩ := scaleExists hn
  have h4 := one_le_pow₀ hr (n:=4)
  have rp : 0<r := by linarith
  have np : 1≤n := by omega
  have big : 145≤n := by omega
  have nn := mul_nonneg (Nat.cast_nonneg (α:=ℝ) (ell n)) (mass_nn n)
  have up : 0<part n := by have := partB big;omega
  have lp : 0≤logB n := by linarith [logPos np]
  have h2 := pow_le_pow_right₀ hr (by decide : 2≤(4:ℕ))
  have h3 := pow_le_pow_right₀ hr (by decide : 3≤(4:ℕ))
  have smallS : S n ≤ 100*r := by
    apply le_trans (capBound big)
    unfold cap
    by_cases f : n%4=0
    · have sp : ¬special n := by unfold special;omega
      rw [ite_eq_right sp,ellFour big f,show part n=n by simp [part,sp]]
      push_cast
      linarith [sigma_le np]
    · have t := factorLog big (ellOther big f)
      split <;> linarith
  by_cases sp : special n
  · have el := ellOther big (by unfold special at sp;omega)
    by_cases l : ell n^3 ≤ n
    · apply suff big smallS (y:=1000*r^2)
      · rw [ite_eq_left sp]
        apply le_of_sq_le_sq _ (by positivity)
        rw [lsq]
        have d : (ell n:ℝ)^3 ≤ n := by exact_mod_cast l
        linarith only [d,eq]
      · simp only [mult,ite_eq_left sp,Nat.cast_ofNat]
        linarith only [eq,h2,h3,h4]
    have sc := sparse big el (cardSmall big el (by omega))
    have aS : S n ≤ 14 := by
      apply le_trans (capBound big)
      rw [cap,ite_eq_left sp]
      linarith
    have e : 2*part n=n := by simp [part,sp];unfold special at sp;omega
    have nc : ¬ (part n).Prime := by
      intro h
      apply nr
      exact ⟨by omega,⟨part n,e.symm⟩,by simpa [part,sp] using h⟩
    have m : 2*ell n^2 ≤ n := by have : ell n^2 ≤ part n := Nat.minFac_sq_le_self up nc;omega
    have a : 2*(ell n:ℝ)^2 ≤ n := by exact_mod_cast m
    have b : (ell n:ℝ) ≤ 710*r^2 := by nlinarith only [a,eq,h4,sq_nonneg r]
    apply suff big aS (y:=19000*r^3)
    · rw [ite_eq_left sp]
      apply le_of_sq_le_sq _ (by positivity)
      rw [lsq]
      nlinarith only [pow_le_pow_left₀ (Nat.cast_nonneg _) b 3, show 0 ≤ r^6 by positivity]
    · simp only [mult,ite_eq_left sp,Nat.cast_ofNat]
      linarith only [eq,h3,h4]
  · apply suff big smallS (y:=0) (by simp [sp])
    simp only [mult,ite_eq_right sp,Nat.cast_one]
    linarith only [eq,h2,h4]
#print axioms tailGood
end Halves

