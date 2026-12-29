import ARTail
noncomputable section
namespace Pairing.Work.Growth
open Finset
set_option maxHeartbeats 2100000
variable {n d e r g : ℕ} {a : ℝ}

attribute [local irreducible] arH afJ
def arTerm (e : ℕ) (a : ℝ) :=
  afJ a e * (((3484798:ℝ)/e)^a * arH ((3484798-1)/e) a)

private theorem arTermEq (e v : ℕ) (a : ℝ) (ep : 0 < e) (eq : e*v=3484798) :
    arTerm e a = afJ a e * ((v:ℝ)^a * arH ((3484798-1)/e) a) := by
  have div : (3484798:ℝ)/e = v := by
    rw [div_eq_iff (by positivity), mul_comm]
    exact_mod_cast eq.symm
  rw [arTerm,div]

private theorem arHNonneg (r : ℕ) (a : ℝ) : 0 ≤ arH r a := by
  unfold arH
  exact sum_nonneg fun _ _ => by unfold ahPower; positivity

private theorem arFl1 : (2839988642901:ℝ)/10000000000 ≤ (3484798:ℝ)^(3/8:ℝ) := by
  apply (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by decide : (8:ℕ) ≠ 0)).mp
  rw [← Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 3484798)]
  norm_num

private theorem arFu1 : (3484798:ℝ)^(3/4:ℝ) ≤ (806553549180918:ℝ)/10000000000 := by
  apply (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by decide : (4:ℕ) ≠ 0)).mp
  rw [← Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 3484798)]
  norm_num


theorem arLo1 : (5575365498962:ℝ)/1000000 ≤ arTerm 1 (3/8) := by
  rw [arTermEq 1 3484798 _ (by decide) (by decide),show (3484798-1:ℕ)/1 = 3484797 by decide]
  refine le_trans ?_ (mul_le_mul arJLo1
    (mul_le_mul arFl1 arH38L3484797 (by norm_num) (by positivity)) (by positivity)
    (afJPos (by norm_num) (by decide : 0 < 1)).le)
  norm_num

theorem arHi1 : arTerm 1 (3/4) ≤ (13661742366111:ℝ)/1000000 := by
  rw [arTermEq 1 3484798 _ (by decide) (by decide),show (3484798-1:ℕ)/1 = 3484797 by decide]
  refine le_trans (mul_le_mul arJHi1
    (mul_le_mul arFu1 arH34U3484797 (arHNonneg _ _) (by positivity))
    (mul_nonneg (by positivity) (arHNonneg _ _)) (by positivity)) ?_
  norm_num

private theorem arFl2 : (2189930614559:ℝ)/10000000000 ≤ (1742399:ℝ)^(3/8:ℝ) := by
  apply (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by decide : (8:ℕ) ≠ 0)).mp
  rw [← Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 1742399)]
  norm_num

private theorem arFu2 : (1742399:ℝ)^(3/4:ℝ) ≤ (479579609658322:ℝ)/10000000000 := by
  apply (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by decide : (4:ℕ) ≠ 0)).mp
  rw [← Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 1742399)]
  norm_num


theorem arLo2 : (1900562257028:ℝ)/1000000 ≤ arTerm 2 (3/8) := by
  rw [arTermEq 2 1742399 _ (by decide) (by decide),show (3484798-1:ℕ)/2 = 1742398 by decide]
  refine le_trans ?_ (mul_le_mul arJLo2
    (mul_le_mul arFl2 arH38L1742398 (by norm_num) (by positivity)) (by positivity)
    (afJPos (by norm_num) (by decide : 0 < 2)).le)
  norm_num

theorem arHi2 : arTerm 2 (3/4) ≤ (12441763323695:ℝ)/1000000 := by
  rw [arTermEq 2 1742399 _ (by decide) (by decide),show (3484798-1:ℕ)/2 = 1742398 by decide]
  refine le_trans (mul_le_mul arJHi2
    (mul_le_mul arFu2 arH34U1742398 (arHNonneg _ _) (by positivity))
    (mul_nonneg (by positivity) (arHNonneg _ _)) (by positivity)) ?_
  norm_num

private theorem arFl1319 : (191966216324:ℝ)/10000000000 ≤ (2642:ℝ)^(3/8:ℝ) := by
  apply (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by decide : (8:ℕ) ≠ 0)).mp
  rw [← Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2642)]
  norm_num

private theorem arFu1319 : (2642:ℝ)^(3/4:ℝ) ≤ (3685102820977:ℝ)/10000000000 := by
  apply (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by decide : (4:ℕ) ≠ 0)).mp
  rw [← Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2642)]
  norm_num


theorem arLo1319 : (916390022364:ℝ)/1000000 ≤ arTerm 1319 (3/8) := by
  rw [arTermEq 1319 2642 _ (by decide) (by decide),show (3484798-1:ℕ)/1319 = 2641 by decide]
  refine le_trans ?_ (mul_le_mul arJLo1319
    (mul_le_mul arFl1319 arH38L2641 (by norm_num) (by positivity)) (by positivity)
    (afJPos (by norm_num) (by decide : 0 < 1319)).le)
  norm_num

theorem arHi1319 : arTerm 1319 (3/4) ≤ (445462104139485:ℝ)/1000000 := by
  rw [arTermEq 1319 2642 _ (by decide) (by decide),show (3484798-1:ℕ)/1319 = 2641 by decide]
  refine le_trans (mul_le_mul arJHi1319
    (mul_le_mul arFu1319 arH34U2641 (arHNonneg _ _) (by positivity))
    (mul_nonneg (by positivity) (arHNonneg _ _)) (by positivity)) ?_
  norm_num

private theorem arFl1321 : (191857175569:ℝ)/10000000000 ≤ (2638:ℝ)^(3/8:ℝ) := by
  apply (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by decide : (8:ℕ) ≠ 0)).mp
  rw [← Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2638)]
  norm_num

private theorem arFu1321 : (2638:ℝ)^(3/4:ℝ) ≤ (3680917581761:ℝ)/10000000000 := by
  apply (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by decide : (4:ℕ) ≠ 0)).mp
  rw [← Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2638)]
  norm_num


theorem arLo1321 : (916043342902:ℝ)/1000000 ≤ arTerm 1321 (3/8) := by
  rw [arTermEq 1321 2638 _ (by decide) (by decide),show (3484798-1:ℕ)/1321 = 2637 by decide]
  refine le_trans ?_ (mul_le_mul arJLo1321
    (mul_le_mul arFl1321 arH38L2637 (by norm_num) (by positivity)) (by positivity)
    (afJPos (by norm_num) (by decide : 0 < 1321)).le)
  norm_num

theorem arHi1321 : arTerm 1321 (3/4) ≤ (445776655910922:ℝ)/1000000 := by
  rw [arTermEq 1321 2638 _ (by decide) (by decide),show (3484798-1:ℕ)/1321 = 2637 by decide]
  refine le_trans (mul_le_mul arJHi1321
    (mul_le_mul arFu1321 arH34U2637 (arHNonneg _ _) (by positivity))
    (mul_nonneg (by positivity) (arHNonneg _ _)) (by positivity)) ?_
  norm_num

private theorem arFl2638 : (148026188463:ℝ)/10000000000 ≤ (1321:ℝ)^(3/8:ℝ) := by
  apply (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by decide : (8:ℕ) ≠ 0)).mp
  rw [← Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 1321)]
  norm_num

private theorem arFu2638 : (1321:ℝ)^(3/4:ℝ) ≤ (2191175247111:ℝ)/10000000000 := by
  apply (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by decide : (4:ℕ) ≠ 0)).mp
  rw [← Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 1321)]
  norm_num


theorem arLo2638 : (311529699528:ℝ)/1000000 ≤ arTerm 2638 (3/8) := by
  rw [arTermEq 2638 1321 _ (by decide) (by decide),show (3484798-1:ℕ)/2638 = 1320 by decide]
  refine le_trans ?_ (mul_le_mul arJLo2638
    (mul_le_mul arFl2638 arH38L1320 (by norm_num) (by positivity)) (by positivity)
    (afJPos (by norm_num) (by decide : 0 < 2638)).le)
  norm_num

theorem arHi2638 : arTerm 2638 (3/4) ≤ (396717755040835:ℝ)/1000000 := by
  rw [arTermEq 2638 1321 _ (by decide) (by decide),show (3484798-1:ℕ)/2638 = 1320 by decide]
  refine le_trans (mul_le_mul arJHi2638
    (mul_le_mul arFu2638 arH34U1320 (arHNonneg _ _) (by positivity))
    (mul_nonneg (by positivity) (arHNonneg _ _)) (by positivity)) ?_
  norm_num

private theorem arFl2642 : (147942106547:ℝ)/10000000000 ≤ (1319:ℝ)^(3/8:ℝ) := by
  apply (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by decide : (8:ℕ) ≠ 0)).mp
  rw [← Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 1319)]
  norm_num

private theorem arFu2642 : (1319:ℝ)^(3/4:ℝ) ≤ (2188686688985:ℝ)/10000000000 := by
  apply (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by decide : (4:ℕ) ≠ 0)).mp
  rw [← Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 1319)]
  norm_num


theorem arLo2642 : (311411000353:ℝ)/1000000 ≤ arTerm 2642 (3/8) := by
  rw [arTermEq 2642 1319 _ (by decide) (by decide),show (3484798-1:ℕ)/2642 = 1318 by decide]
  refine le_trans ?_ (mul_le_mul arJLo2642
    (mul_le_mul arFl2642 arH38L1318 (by norm_num) (by positivity)) (by positivity)
    (afJPos (by norm_num) (by decide : 0 < 2642)).le)
  norm_num

theorem arHi2642 : arTerm 2642 (3/4) ≤ (396993324688272:ℝ)/1000000 := by
  rw [arTermEq 2642 1319 _ (by decide) (by decide),show (3484798-1:ℕ)/2642 = 1318 by decide]
  refine le_trans (mul_le_mul arJHi2642
    (mul_le_mul arFu2642 arH34U1318 (arHNonneg _ _) (by positivity))
    (mul_nonneg (by positivity) (arHNonneg _ _)) (by positivity)) ?_
  norm_num

private theorem arFl1742399 : (12968395546:ℝ)/10000000000 ≤ (2:ℝ)^(3/8:ℝ) := by
  apply (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by decide : (8:ℕ) ≠ 0)).mp
  rw [← Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2)]
  norm_num

private theorem arFu1742399 : (2:ℝ)^(3/4:ℝ) ≤ (16817928306:ℝ)/10000000000 := by
  apply (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by decide : (4:ℕ) ≠ 0)).mp
  rw [← Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2)]
  norm_num


theorem arLo1742399 : (61627079757:ℝ)/1000000 ≤ arTerm 1742399 (3/8) := by
  rw [arTermEq 1742399 2 _ (by decide) (by decide),show (3484798-1:ℕ)/1742399 = 1 by decide]
  refine le_trans ?_ (mul_le_mul arJLo1742399
    (mul_le_mul arFl1742399 arH38L1 (by norm_num) (by positivity)) (by positivity)
    (afJPos (by norm_num) (by decide : 0 < 1742399)).le)
  norm_num

theorem arHi1742399 : arTerm 1742399 (3/4) ≤ (3867905053927891:ℝ)/1000000 := by
  rw [arTermEq 1742399 2 _ (by decide) (by decide),show (3484798-1:ℕ)/1742399 = 1 by decide]
  refine le_trans (mul_le_mul arJHi1742399
    (mul_le_mul arFu1742399 arH34U1 (arHNonneg _ _) (by positivity))
    (mul_nonneg (by positivity) (arHNonneg _ _)) (by positivity)) ?_
  norm_num

#print axioms arLo1742399
#print axioms arHi1742399
end Pairing.Work.Growth
