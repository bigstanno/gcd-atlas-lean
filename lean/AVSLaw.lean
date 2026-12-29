import AVSAt
import AVSTransfer
noncomputable section
namespace Pairing.Work.Growth
open Finset Board Filter
open scoped Topology
set_option maxHeartbeats 3000000
variable {m n p q : ℕ} {a : ℝ}

/-- Explicit sufficient exponent and prime cutoffs. -/
def avsB (p : ℕ) (ε : ℝ) :=
  max 2 (Real.log (max (576*(p:ℝ)^2) (12/ε)) / Real.log (3/2))

def avsQ (p : ℕ) (ε : ℝ) :=
  max (3*p) (max 5000000 (⌊2048 * (p:ℝ)^(avsB p ε)⌋₊ + 1))

private theorem exponent {ε : ℝ} (he : 0 < ε) (ha : avsB p ε < a) :
    2 ≤ a ∧ 576 * (p:ℝ)^2 * ((2:ℝ)/3)^a < 1 ∧ 12*((2:ℝ)/3)^a < ε := by
  let C := max (576*(p:ℝ)^2) (12/ε)
  have hb := (max_lt_iff.mp ha).2
  have cp : 0 < C := lt_of_lt_of_le (by positivity : 0 < 12/ε) (le_max_right _ _)
  have lp : 0 < Real.log (3/2) := Real.log_pos (by norm_num)
  have e : C < ((3:ℝ)/2)^a := by
    rw [← Real.log_lt_log_iff cp (by positivity), Real.log_rpow (by norm_num : (0:ℝ)<3/2)]
    exact (div_lt_iff₀ lp).mp hb
  have t : C * ((2:ℝ)/3)^a < 1 := by
    have h := mul_lt_mul_of_pos_right e (by positivity : 0 < ((2:ℝ)/3)^a)
    rw [←Real.mul_rpow (by norm_num) (by norm_num),show (3:ℝ)/2*(2/3)=1 by norm_num,
      Real.one_rpow] at h
    exact h
  have h := (mul_le_mul_of_nonneg_right (le_max_right (576*(p:ℝ)^2) (12/ε))
    (show 0 ≤ ((2:ℝ)/3)^a by positivity)).trans_lt t
  rw [div_mul_eq_mul_div,div_lt_one he] at h
  exact ⟨(max_lt_iff.mp ha).1.le,(mul_le_mul_of_nonneg_right (le_max_left _ _)
    (by positivity)).trans_lt t,h⟩

/-- Two corrections with an explicit error, expressed at the predicted exponent. -/
theorem avsCorrection (hp : p.Prime) (hq : q.Prime) (pg : 3 ≤ p) (far : 3*p ≤ q)
    (ha : 2 ≤ a) (tie : nScore a (2*(p*q)) = 1)
    (small : 576 * (p:ℝ)^2 * ((2:ℝ)/3)^a < 1) :
    let b := avsCenter p q
    0 < b-a ∧ b-a ≤ 12*((2:ℝ)/3)^a ∧ b-a ≤ 18*((2:ℝ)/3)^b ∧
      |a - (b - (2/3*((2:ℝ)/3)^b + 5/2*((1:ℝ)/2)^b)/Real.log p)| ≤
        675*(p:ℝ)^2*((4:ℝ)/9)^b/Real.log p := by
  obtain ⟨pos,bound,error⟩ := avsAt hp hq pg far ha tie small
  exact avsTransfer (by exact_mod_cast pg) ha small pos bound error

/-- A sufficient q cutoff gives uniqueness, approach from below, requested
accuracy for the original prediction and an explicit two-term expansion. -/
theorem avsLaw (hp : p.Prime) (pg : 3 ≤ p) {ε : ℝ} (he : 0 < ε)
    (hq : q.Prime) (large : avsQ p ε ≤ q) :
    let b := Real.log (8*(p:ℝ)*q) / Real.log p
    ∃ v : ℝ, 0 < v ∧ nScore v (2*(p*q)) = 1 ∧
      (∀ t : ℝ, 0 < t → nScore t (2*(p*q)) = 1 → t = v) ∧
      0 < b-v ∧ b-v < ε ∧ b-v ≤ 18*((2:ℝ)/3)^b ∧
      |v - (b - (2/3*((2:ℝ)/3)^b + 5/2*((1:ℝ)/2)^b)/Real.log p)| ≤
        675*(p:ℝ)^2*((4:ℝ)/9)^b/Real.log p := by
  intro b
  unfold avsQ at large
  have sz : 5000000 ≤ 2*(p*q) := by
    have := Nat.le_mul_of_pos_left q hp.pos
    omega
  have cut : 2048 * (p:ℝ)^(avsB p ε) < q :=
    (Nat.floor_lt (by positivity)).mp (by omega)
  obtain ⟨v,hv,pos,tie,unique⟩ := avsEscape hp hq pg (by omega) sz cut
  obtain ⟨lo,small,accuracy⟩ := exponent he hv
  obtain ⟨d,r,s,error⟩ := avsCorrection hp hq pg (by omega) lo tie small
  exact ⟨v,pos,tie,unique,d,r.trans_lt accuracy,s,error⟩

/-- Arbitrarily large primes meet the simultaneous cutoff. -/
theorem avsNonvacuous (hp : p.Prime) (pg : 3 ≤ p) (N : ℕ) {ε : ℝ} (he : 0 < ε) :
    ∃ q : ℕ, q.Prime ∧ N < q ∧ ∃ v : ℝ, 0 < v ∧ nScore v (2*(p*q)) = 1 ∧
      0 < avsCenter p q-v ∧ avsCenter p q-v < ε := by
  obtain ⟨q,large,hq⟩ := Nat.exists_infinite_primes (max (N+1) (avsQ p ε))
  obtain ⟨v,hv,tie,_,d,e,_⟩ := avsLaw hp pg he hq (by omega)
  exact ⟨q,hq,by omega,v,hv,tie,d,e⟩

#print axioms avsCorrection
#print axioms avsLaw
#print axioms avsNonvacuous
end Pairing.Work.Growth
