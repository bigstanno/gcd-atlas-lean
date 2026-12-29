import ARValues
noncomputable section
namespace Pairing.Work.Growth
open Finset
set_option maxHeartbeats 2100000
variable {n d e r g : ℕ} {a : ℝ}

attribute [local irreducible] arH afJ

private theorem arSum {a : ℝ} (ha : 0 < a) :
    (∑ i ∈ range (3484798-1), ahL 3484798 1 a a i) =
      (arTerm 1 a + (arTerm 2 a + (arTerm 1319 a + (arTerm 1321 a + (arTerm 2638 a + (arTerm 2642 a + arTerm 1742399 a)))))) := by
  rw [arPopSum (by decide) ha, arDivs]
  change (∑ e ∈ ({1,2,1319,1321,2638,2642,1742399,3484798} : Finset ℕ), arTerm e a) = _
  have zero : arTerm 3484798 a = 0 := by
    rw [arTerm,show (3484798-1:ℕ)/3484798=0 by decide]
    simp [arH]
  rw [sum_insert (by decide), sum_insert (by decide), sum_insert (by decide), sum_insert (by decide), sum_insert (by decide), sum_insert (by decide), sum_insert (by decide), sum_singleton,zero,add_zero]

attribute [local irreducible] arTerm ahL ahV

theorem arPopLo :
    (9992928900894:ℝ)/1000000 ≤ ∑ i ∈ range (3484798-1), ahL 3484798 1 (3/8) (3/8) i := by
  rw [arSum (by norm_num)]
  refine le_trans ?_ (add_le_add arLo1 (add_le_add arLo2 (add_le_add arLo1319 (add_le_add arLo1321 (add_le_add arLo2638 (add_le_add arLo2642 arLo1742399))))))
  norm_num

theorem arPopHi :
    (∑ i ∈ range (3484798-1), ahL 3484798 1 (3/4) (3/4) i) ≤ (5578958399397211:ℝ)/1000000 := by
  rw [arSum (by norm_num)]
  refine le_trans (add_le_add arHi1 (add_le_add arHi2 (add_le_add arHi1319 (add_le_add arHi1321 (add_le_add arHi2638 (add_le_add arHi2642 arHi1742399)))))) ?_
  norm_num

theorem arVBound : (8222:ℝ)/1000 ≤ ahV 3484798 (3/8) := by
  apply le_of_mul_le_mul_right _ (ahPopPos (n:=3484798) (by decide))
  rw [arPopV (by decide),show (2:ℝ)*(3/8)=3/4 by norm_num]
  refine le_trans ?_ (sub_le_sub (pow_le_pow_left₀ (by norm_num) arPopLo 2) arPopHi)
  norm_num [ahPop]

#print axioms arPopLo
#print axioms arPopHi
#print axioms arVBound
end Pairing.Work.Growth
