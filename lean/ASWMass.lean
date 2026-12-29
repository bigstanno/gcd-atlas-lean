import ASWValues
noncomputable section
namespace Pairing.Work.Growth
open Finset
set_option maxHeartbeats 2100000
variable {n d e r g : ℕ} {a : ℝ}

attribute [local irreducible] arH afJ

private theorem aswSum {a : ℝ} (ha : 0 < a) :
    (∑ i ∈ range (3505934-1), ahL 3505934 1 a a i) =
      (aswTerm 1 a + (aswTerm 2 a + (aswTerm 1321 a + (aswTerm 1327 a + (aswTerm 2642 a + (aswTerm 2654 a + aswTerm 1752967 a)))))) := by
  rw [arPopSum (by decide) ha, aswDivs]
  change (∑ e ∈ ({1,2,1321,1327,2642,2654,1752967,3505934} : Finset ℕ), aswTerm e a) = _
  have zero : aswTerm 3505934 a = 0 := by
    rw [aswTerm,show (3505934-1:ℕ)/3505934=0 by decide]
    simp [arH]
  rw [sum_insert (by decide), sum_insert (by decide), sum_insert (by decide), sum_insert (by decide), sum_insert (by decide), sum_insert (by decide), sum_insert (by decide), sum_singleton,zero,add_zero]

attribute [local irreducible] aswTerm ahL ahV

theorem aswPopLo :
    (10051634014527:ℝ)/1000000 ≤ ∑ i ∈ range (3505934-1), ahL 3505934 1 (3/8) (3/8) i := by
  rw [aswSum (by norm_num)]
  refine le_trans ?_ (add_le_add aswLo1 (add_le_add aswLo2 (add_le_add aswLo1321 (add_le_add aswLo1327 (add_le_add aswLo2642 (add_le_add aswLo2654 aswLo1752967))))))
  norm_num

theorem aswPopHi :
    (∑ i ∈ range (3505934-1), ahL 3505934 1 (3/4) (3/4) i) ≤ (5627339715084163:ℝ)/1000000 := by
  rw [aswSum (by norm_num)]
  refine le_trans (add_le_add aswHi1 (add_le_add aswHi2 (add_le_add aswHi1321 (add_le_add aswHi1327 (add_le_add aswHi2642 (add_le_add aswHi2654 aswHi1752967)))))) ?_
  norm_num

theorem aswVBound : (8219436:ℝ)/1000000 ≤ ahV 3505934 (3/8) := by
  apply le_of_mul_le_mul_right _ (ahPopPos (n:=3505934) (by decide))
  rw [arPopV (by decide),show (2:ℝ)*(3/8)=3/4 by norm_num]
  refine le_trans ?_ (sub_le_sub (pow_le_pow_left₀ (by norm_num) aswPopLo 2) aswPopHi)
  norm_num [ahPop]

#print axioms aswPopLo
#print axioms aswPopHi
#print axioms aswVBound
end Pairing.Work.Growth
