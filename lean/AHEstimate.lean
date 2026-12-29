import AHScale
import AHScalar
noncomputable section
namespace Pairing.Work.Growth
open Finset
set_option maxHeartbeats 2400000
variable {n d : ℕ} {a : ℝ}

def ahLead (n : ℕ) (a : ℝ) :=
  ((n:ℝ)*ahB n a)^2 - (1-2*a)^2 * ahV n a * ((n:ℝ)^2 / (1-a)^2)
def ahErr (n : ℕ) (a : ℝ) := 32 * ((n:ℝ)*ahB n a)*(n:ℝ)^(2*a)
def ahMult (n : ℕ) (a : ℝ) := (1-2*a)^2 * ((n:ℝ)^a)^6
def ahA (S : Finset ℕ) (a : ℝ) := ∑ d ∈ S, afJ a d / (d:ℝ)^2

theorem ahPopPos (hn : 4 ≤ n) : 0 < ahPop n := by
  have h : (4:ℝ) ≤ n := by exact_mod_cast hn
  unfold ahPop
  exact mul_pos (by linarith) (by linarith)

theorem ahVPos (hn : 4 ≤ n) (a : ℝ) : 0 ≤ ahV n a := by
  apply div_nonneg _ (ahPopPos hn).le
  apply ahQNonneg
  intro i
  simp only [ahL,one_dvd,ite_true,ahPower]
  positivity

theorem ahErrPos (hn : 4 ≤ n) (ha : 0 < a) : 0 ≤ ahErr n a := by
  have bp := ahBOne hn ha
  unfold ahErr
  positivity

theorem ahIndividual (hn : 4 ≤ n) (hd : 1 ≤ d) (card : n.divisors.card ≤ 8)
    (ha : 0 < a) (au : 2*a < 1) :
    (afJ a d/(d:ℝ)^2)*ahLead n a -
      ahErr n a * (afJ a d/(d:ℝ)^2 * (d:ℝ)^(1-2*a)) ≤
    ahMult n a * afPart (n-1) a d := by
  have dp : 0 < (d:ℝ) := by exact_mod_cast hd
  have ua : 0 < 1-a := by linarith
  have x : (d:ℝ)^2 * ahQ n (ahX n d a) ≤ (n:ℝ)^2 / (1-a)^2 := by
    rw [le_div_iff₀ (by positivity)]
    linarith only [ahXHi hn hd ha au]
  have y := ahYLo hn hd card ha au
  have u := mul_le_mul_of_nonneg_left x (mul_nonneg (sq_nonneg (1-2*a)) (ahVPos hn a))
  have z : ahLead n a - ahErr n a * (d:ℝ)^(1-2*a) ≤
      (d:ℝ)^2 * (1-2*a)^2 *
      (ahQ n (ahL n d a (2*a)) - ahV n a * ahQ n (ahX n d a)) := by
    unfold ahLead ahErr
    linarith only [y,u]
  have j : 0 ≤ afJ a d / (d:ℝ)^2 := div_nonneg (afJPos ha hd).le (sq_nonneg _)
  rw [ahMult,mul_assoc,ahScale hn]
  refine le_trans (le_of_eq (by ring : _ = afJ a d / (d:ℝ)^2 *
    (ahLead n a - ahErr n a * (d:ℝ)^(1-2*a)))) ?_
  refine (mul_le_mul_of_nonneg_left z j).trans_eq ?_
  field_simp

theorem ahBundle (hn : 4 ≤ n) (card : n.divisors.card ≤ 8) (ha : 0 < a) (au : 2*a < 1)
    (S : Finset ℕ) (sub : S ⊆ Icc 1 (n-1)) :
    ahA S a * ahLead n a - ahErr n a * (1+Real.log n) ≤ ahMult n a * ahNet n a S := by
  have h := sum_le_sum (s:=S) (fun d hd =>
    ahIndividual hn (mem_Icc.mp (sub hd)).1 card ha au)
  rw [sum_sub_distrib,← sum_mul,← mul_sum,← mul_sum] at h
  exact (sub_le_sub_left (mul_le_mul_of_nonneg_left (ahHarmBound hn S sub ha)
    (ahErrPos hn ha)) _).trans h
#print axioms ahBundle
end Pairing.Work.Growth
