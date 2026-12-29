import ANCollect
import ANPass
noncomputable section
namespace Pairing.Work.Growth
open Finset
set_option maxHeartbeats 2100000
variable {n d e r g : ℕ} {a : ℝ}

theorem anProxy (hn : 4 ≤ n) (ap : 0 < a) (hd : 2 ≤ d) :
    alP n d a - alN n d a = (ahPop n*((n:ℝ)^a)^2) *
        ((1-1/(d:ℝ)^(2*a)) * anGain n ((n-1)/d) (Nat.gcd d n) d a) := by
  have dp : 1 ≤ d := by omega
  have dr : (0:ℝ) < d := by exact_mod_cast dp
  have hp := afJPos ap dp
  have t := anExact hn dp a
  have q := (alExact hn d a).1
  have eq : alBr n d a = (ahPop n*((n:ℝ)^a)^2) *
      (anGain n ((n-1)/d) (Nat.gcd d n) d a / (d:ℝ)^(2*a)) := by
    apply mul_left_cancel₀ hp.ne'
    rw [← q]
    calc
      _ = (ahPop n*((n:ℝ)^a)^2) * (((n:ℝ)^a)^4 * afPart (n-1) a d) := by ring
      _ = _ := by rw [t,anRate]; ring
  rw [(alExact hn d a).2,alCoef,ite_eq_right (show d ≠ 1 by omega),eq]
  field_simp

/-- An index may be replaced by a later representative, as long as it has
the same number of multiples and the representative's gcd divides its gcd. -/
theorem anReplace (hn : 4 ≤ n) (ap : 0 < a) (hd : 1 ≤ d) (le : d ≤ e)
    (same : (n-1)/d = (n-1)/e) (dv : Nat.gcd e n ∣ Nat.gcd d n) (one : d=1 → e=1) :
    min (alP n e a - alN n e a) 0 ≤ ahPop n * ((n:ℝ)^a)^6 * afPart (n-1) a d := by
  rcases eq_or_lt_of_le hd with eq|gt
  · rw [(one eq.symm).trans eq]
    exact (alMinor hn hd ap).1
  have eg : 2 ≤ e := by omega
  have p := anCharge hn ap gt le dv
  rw [anPrice,same] at p
  have pos : 0 ≤ 1-1/(e:ℝ)^(2*a) :=
    (show 0 ≤ anRate d a from div_nonneg (afJPos ap hd).le (by positivity)).trans
      (anRateCeil gt le ap)
  have pn : 0 ≤ ahPop n*((n:ℝ)^a)^2 := mul_nonneg (ahPopPos hn).le (sq_nonneg _)
  rw [mul_max_of_nonneg _ _ pos, mul_neg,mul_zero] at p
  have c := mul_le_mul_of_nonneg_left
    ((mul_le_mul_of_nonneg_left (le_max_left _ _) (show 0 ≤ ((n:ℝ)^a)^4 by positivity)).trans p) pn
  simp only [mul_max_of_nonneg _ _ pn,mul_neg,mul_zero,← anProxy hn ap eg] at c
  rw [← neg_le_neg_iff]
  refine le_trans (le_of_eq ?_) (c.trans (max_le (neg_le_neg (min_le_left _ _))
    (neg_nonneg.mpr (min_le_right _ _))))
  ring

#print axioms anReplace
end Pairing.Work.Growth
