import ALHMain
noncomputable section
namespace Pairing.Work.Growth
open Finset
set_option maxHeartbeats 2500000
variable {a b : ℝ} {n d q : ℕ}
variable {c : ℝ}
def amMass (n : ℕ) (a : ℝ) := ((n:ℝ)*ahB n a)^2

theorem amMassPos (hn : 4 ≤ n) (ap : 0 < a) : 0 < amMass n a := by
  have t : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  have h := zero_lt_one.trans_le (ahBOne hn ap)
  unfold amMass
  positivity

theorem amLead (hn : 4 ≤ n) (ap : 0 < a) (au : 2*a < 1)
    (gap : (n:ℝ)^2 * (1-2*a)^2 ≤ ahPop n * (1-a)^4 * (1-c)) :
    c * amMass n a ≤ ahLead n a := by
  have mp := ahPopPos hn
  have ua : 0 < 1-a := by linarith
  have v : ahV n a * ahPop n * (1-a)^2 ≤ amMass n a := by
    rw [ahV,div_mul_cancel₀ _ mp.ne',mul_comm]
    exact ahVHi hn ap au
  have u : (1-2*a)^2 * ahV n a * ((n:ℝ)^2/(1-a)^2) ≤ amMass n a*(1-c) := by
    apply le_of_mul_le_mul_right _ (show 0 < ahPop n * (1-a)^4 by positivity)
    calc
      _ = ahV n a * ahPop n * (1-a)^2 * ((n:ℝ)^2 * (1-2*a)^2) := by field_simp
      _ ≤ _ := (mul_le_mul_of_nonneg_right v (by positivity)).trans
        ((mul_le_mul_of_nonneg_left gap (amMassPos hn ap).le).trans_eq (by ring))
  change c * amMass n a ≤ amMass n a - _
  linarith only [u]

theorem amFee (hn : 4 ≤ n) (ap : 0 < a) (d : ℕ)
    (cut : 32*(d:ℝ)^(1-2*a) ≤ c * (n:ℝ)^(1-2*a)) :
    ahErr n a * (d:ℝ)^(1-2*a) ≤ c * amMass n a := by
  have np : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  have base := ahBOne hn ap
  have e : 32 * (d:ℝ)^(1-2*a) * (n:ℝ)^(2*a) ≤ c * n := by
    refine (mul_le_mul_of_nonneg_right cut (by positivity)).trans_eq ?_
    rw [mul_assoc,← Real.rpow_add np,sub_add_cancel,Real.rpow_one]
  have cp : 0 ≤ c * (n:ℝ) := (by positivity : (0:ℝ) ≤ 32 * (d:ℝ)^(1-2*a) * (n:ℝ)^(2*a)).trans e
  have v := e.trans (le_mul_of_one_le_right cp base)
  unfold ahErr amMass
  linarith only [mul_le_mul_of_nonneg_left v (show 0 ≤ (n:ℝ)*ahB n a by positivity)]

theorem amBare (hn : 4 ≤ n) (hd : 1 ≤ d) (ap : 0 < a) (au : 2*a < 1)
    (lead : c * amMass n a ≤ ahLead n a) :
    -(afJ a d/(d:ℝ)^2 * ((1-c)*amMass n a)) ≤ ahMult n a * afPart (n-1) a d := by
  have dp : 0 < (d:ℝ) := by exact_mod_cast hd
  have ua : 0 < 1-a := by linarith
  have x : (d:ℝ)^2 * ahQ n (ahX n d a) ≤ (n:ℝ)^2 / (1-a)^2 := by
    rw [le_div_iff₀ (by positivity)]
    linarith only [ahXHi hn hd ap au]
  have y : 0 ≤ ahQ n (ahL n d a (2*a)) := by
    apply ahQNonneg
    intro i
    unfold ahL ahPower
    split <;> positivity
  have u := mul_le_mul_of_nonneg_left x (mul_nonneg (sq_nonneg (1-2*a)) (ahVPos hn a))
  have z : -((1-c)*amMass n a) ≤
      (d:ℝ)^2 * (1-2*a)^2 *
      (ahQ n (ahL n d a (2*a)) - ahV n a * ahQ n (ahX n d a)) := by
    change c * amMass n a ≤ amMass n a - _ at lead
    linarith only [lead,u,mul_nonneg (show 0 ≤ (d:ℝ)^2*(1-2*a)^2 by positivity) y]
  have j : 0 ≤ afJ a d / (d:ℝ)^2 := div_nonneg (afJPos ap hd).le (sq_nonneg _)
  rw [ahMult,mul_assoc,ahScale hn,← mul_neg]
  refine (mul_le_mul_of_nonneg_left z j).trans_eq ?_
  field_simp
#print axioms amBare
end Pairing.Work.Growth
