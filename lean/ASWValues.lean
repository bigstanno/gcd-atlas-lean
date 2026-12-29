import ASWTail
noncomputable section
namespace Pairing.Work.Growth
open Finset
set_option maxHeartbeats 2100000
variable {n d e r g : ℕ} {a : ℝ}

attribute [local irreducible] arH afJ
def aswTerm (e : ℕ) (a : ℝ) :=
  afJ a e * (((3505934:ℝ)/e)^a * arH ((3505934-1)/e) a)

private theorem aswTermEq (e v : ℕ) (a : ℝ) (ep : 0 < e) (eq : e*v=3505934) :
    aswTerm e a = afJ a e * ((v:ℝ)^a * arH ((3505934-1)/e) a) := by
  have div : (3505934:ℝ)/e = v := by
    rw [div_eq_iff (by positivity), mul_comm]
    exact_mod_cast eq.symm
  rw [aswTerm,div]

private theorem aswHNonneg (r : ℕ) (a : ℝ) : 0 ≤ arH r a := by
  unfold arH
  exact sum_nonneg fun _ _ => by unfold ahPower; positivity

private theorem aswFl1 : (2846435853089:ℝ)/10000000000 ≤ (3505934:ℝ)^(3/8:ℝ) := by
  apply (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by decide : (8:ℕ) ≠ 0)).mp
  rw [← Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 3505934)]
  norm_num

private theorem aswFu1 : (3505934:ℝ)^(3/4:ℝ) ≤ (810219706575603:ℝ)/10000000000 := by
  apply (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by decide : (4:ℕ) ≠ 0)).mp
  rw [← Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 3505934)]
  norm_num


theorem aswLo1 : (5609182404850:ℝ)/1000000 ≤ aswTerm 1 (3/8) := by
  rw [aswTermEq 1 3505934 _ (by decide) (by decide),show (3505934-1:ℕ)/1 = 3505933 by decide]
  refine le_trans ?_ (mul_le_mul aswJLo1
    (mul_le_mul aswFl1 aswH38L3505933 (by norm_num) (by positivity)) (by positivity)
    (afJPos (by norm_num) (by decide : 0 < 1)).le)
  norm_num

theorem aswHi1 : aswTerm 1 (3/4) ≤ (13745024861070:ℝ)/1000000 := by
  rw [aswTermEq 1 3505934 _ (by decide) (by decide),show (3505934-1:ℕ)/1 = 3505933 by decide]
  refine le_trans (mul_le_mul aswJHi1
    (mul_le_mul aswFu1 aswH34U3505933 (aswHNonneg _ _) (by positivity))
    (mul_nonneg (by positivity) (aswHNonneg _ _)) (by positivity)) ?_
  norm_num

private theorem aswFl2 : (2194902093232:ℝ)/10000000000 ≤ (1752967:ℝ)^(3/8:ℝ) := by
  apply (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by decide : (8:ℕ) ≠ 0)).mp
  rw [← Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 1752967)]
  norm_num

private theorem aswFu2 : (1752967:ℝ)^(3/4:ℝ) ≤ (481759519887562:ℝ)/10000000000 := by
  apply (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by decide : (4:ℕ) ≠ 0)).mp
  rw [← Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 1752967)]
  norm_num


theorem aswLo2 : (1912090176680:ℝ)/1000000 ≤ aswTerm 2 (3/8) := by
  rw [aswTermEq 2 1752967 _ (by decide) (by decide),show (3505934-1:ℕ)/2 = 1752966 by decide]
  refine le_trans ?_ (mul_le_mul aswJLo2
    (mul_le_mul aswFl2 aswH38L1752966 (by norm_num) (by positivity)) (by positivity)
    (afJPos (by norm_num) (by decide : 0 < 2)).le)
  norm_num

theorem aswHi2 : aswTerm 2 (3/4) ≤ (12517683136692:ℝ)/1000000 := by
  rw [aswTermEq 2 1752967 _ (by decide) (by decide),show (3505934-1:ℕ)/2 = 1752966 by decide]
  refine le_trans (mul_le_mul aswJHi2
    (mul_le_mul aswFu2 aswH34U1752966 (aswHNonneg _ _) (by positivity))
    (mul_nonneg (by positivity) (aswHNonneg _ _)) (by positivity)) ?_
  norm_num

private theorem aswFl1321 : (192292720810:ℝ)/10000000000 ≤ (2654:ℝ)^(3/8:ℝ) := by
  apply (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by decide : (8:ℕ) ≠ 0)).mp
  rw [← Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2654)]
  norm_num

private theorem aswFu1321 : (2654:ℝ)^(3/4:ℝ) ≤ (3697649047670:ℝ)/10000000000 := by
  apply (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by decide : (4:ℕ) ≠ 0)).mp
  rw [← Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2654)]
  norm_num


theorem aswLo1321 : (921616985693:ℝ)/1000000 ≤ aswTerm 1321 (3/8) := by
  rw [aswTermEq 1321 2654 _ (by decide) (by decide),show (3505934-1:ℕ)/1321 = 2653 by decide]
  refine le_trans ?_ (mul_le_mul aswJLo1321
    (mul_le_mul aswFl1321 aswH38L2653 (by norm_num) (by positivity)) (by positivity)
    (afJPos (by norm_num) (by decide : 0 < 1321)).le)
  norm_num

theorem aswHi1321 : aswTerm 1321 (3/4) ≤ (448572951904202:ℝ)/1000000 := by
  rw [aswTermEq 1321 2654 _ (by decide) (by decide),show (3505934-1:ℕ)/1321 = 2653 by decide]
  refine le_trans (mul_le_mul aswJHi1321
    (mul_le_mul aswFu1321 aswH34U2653 (aswHNonneg _ _) (by positivity))
    (mul_nonneg (by positivity) (aswHNonneg _ _)) (by positivity)) ?_
  norm_num

private theorem aswFl1327 : (191966216324:ℝ)/10000000000 ≤ (2642:ℝ)^(3/8:ℝ) := by
  apply (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by decide : (8:ℕ) ≠ 0)).mp
  rw [← Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2642)]
  norm_num

private theorem aswFu1327 : (2642:ℝ)^(3/4:ℝ) ≤ (3685102820977:ℝ)/10000000000 := by
  apply (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by decide : (4:ℕ) ≠ 0)).mp
  rw [← Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2642)]
  norm_num


theorem aswLo1327 : (920574556421:ℝ)/1000000 ≤ aswTerm 1327 (3/8) := by
  rw [aswTermEq 1327 2642 _ (by decide) (by decide),show (3505934-1:ℕ)/1327 = 2641 by decide]
  refine le_trans ?_ (mul_le_mul aswJLo1327
    (mul_le_mul aswFl1327 aswH38L2641 (by norm_num) (by positivity)) (by positivity)
    (afJPos (by norm_num) (by decide : 0 < 1327)).le)
  norm_num

theorem aswHi1327 : aswTerm 1327 (3/4) ≤ (449521053558870:ℝ)/1000000 := by
  rw [aswTermEq 1327 2642 _ (by decide) (by decide),show (3505934-1:ℕ)/1327 = 2641 by decide]
  refine le_trans (mul_le_mul aswJHi1327
    (mul_le_mul aswFu1327 aswH34U2641 (aswHNonneg _ _) (by positivity))
    (mul_nonneg (by positivity) (aswHNonneg _ _)) (by positivity)) ?_
  norm_num

private theorem aswFl2642 : (148277957840:ℝ)/10000000000 ≤ (1327:ℝ)^(3/8:ℝ) := by
  apply (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by decide : (8:ℕ) ≠ 0)).mp
  rw [← Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 1327)]
  norm_num

private theorem aswFu2642 : (1327:ℝ)^(3/4:ℝ) ≤ (2198635278136:ℝ)/10000000000 := by
  apply (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by decide : (4:ℕ) ≠ 0)).mp
  rw [← Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 1327)]
  norm_num


theorem aswLo2642 : (313309156185:ℝ)/1000000 ≤ aswTerm 2642 (3/8) := by
  rw [aswTermEq 2642 1327 _ (by decide) (by decide),show (3505934-1:ℕ)/2642 = 1326 by decide]
  refine le_trans ?_ (mul_le_mul aswJLo2642
    (mul_le_mul aswFl2642 aswH38L1326 (by norm_num) (by positivity)) (by positivity)
    (afJPos (by norm_num) (by decide : 0 < 2642)).le)
  norm_num

theorem aswHi2642 : aswTerm 2642 (3/4) ≤ (399501919135200:ℝ)/1000000 := by
  rw [aswTermEq 2642 1327 _ (by decide) (by decide),show (3505934-1:ℕ)/2642 = 1326 by decide]
  refine le_trans (mul_le_mul aswJHi2642
    (mul_le_mul aswFu2642 aswH34U1326 (aswHNonneg _ _) (by positivity))
    (mul_nonneg (by positivity) (aswHNonneg _ _)) (by positivity)) ?_
  norm_num

private theorem aswFl2654 : (148026188463:ℝ)/10000000000 ≤ (1321:ℝ)^(3/8:ℝ) := by
  apply (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by decide : (8:ℕ) ≠ 0)).mp
  rw [← Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 1321)]
  norm_num

private theorem aswFu2654 : (1321:ℝ)^(3/4:ℝ) ≤ (2191175247111:ℝ)/10000000000 := by
  apply (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by decide : (4:ℕ) ≠ 0)).mp
  rw [← Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 1321)]
  norm_num


theorem aswLo2654 : (312952245732:ℝ)/1000000 ≤ aswTerm 2654 (3/8) := by
  rw [aswTermEq 2654 1321 _ (by decide) (by decide),show (3505934-1:ℕ)/2654 = 1320 by decide]
  refine le_trans ?_ (mul_le_mul aswJLo2654
    (mul_le_mul aswFl2654 aswH38L1320 (by norm_num) (by positivity)) (by positivity)
    (afJPos (by norm_num) (by decide : 0 < 2654)).le)
  norm_num

theorem aswHi2654 : aswTerm 2654 (3/4) ≤ (400332557035724:ℝ)/1000000 := by
  rw [aswTermEq 2654 1321 _ (by decide) (by decide),show (3505934-1:ℕ)/2654 = 1320 by decide]
  refine le_trans (mul_le_mul aswJHi2654
    (mul_le_mul aswFu2654 aswH34U1320 (aswHNonneg _ _) (by positivity))
    (mul_nonneg (by positivity) (aswHNonneg _ _)) (by positivity)) ?_
  norm_num

private theorem aswFl1752967 : (12968395546:ℝ)/10000000000 ≤ (2:ℝ)^(3/8:ℝ) := by
  apply (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by decide : (8:ℕ) ≠ 0)).mp
  rw [← Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2)]
  norm_num

private theorem aswFu1752967 : (2:ℝ)^(3/4:ℝ) ≤ (16817928306:ℝ)/10000000000 := by
  apply (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by decide : (4:ℕ) ≠ 0)).mp
  rw [← Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2)]
  norm_num


theorem aswLo1752967 : (61908488966:ℝ)/1000000 ≤ aswTerm 1752967 (3/8) := by
  rw [aswTermEq 1752967 2 _ (by decide) (by decide),show (3505934-1:ℕ)/1752967 = 1 by decide]
  refine le_trans ?_ (mul_le_mul aswJLo1752967
    (mul_le_mul aswFl1752967 aswH38L1 (by norm_num) (by positivity)) (by positivity)
    (afJPos (by norm_num) (by decide : 0 < 1752967)).le)
  norm_num

theorem aswHi1752967 : aswTerm 1752967 (3/4) ≤ (3903148525452405:ℝ)/1000000 := by
  rw [aswTermEq 1752967 2 _ (by decide) (by decide),show (3505934-1:ℕ)/1752967 = 1 by decide]
  refine le_trans (mul_le_mul aswJHi1752967
    (mul_le_mul aswFu1752967 aswH34U1 (aswHNonneg _ _) (by positivity))
    (mul_nonneg (by positivity) (aswHNonneg _ _)) (by positivity)) ?_
  norm_num

#print axioms aswLo1752967
#print axioms aswHi1752967
end Pairing.Work.Growth
