import ATStrict
import ATFiveBound
import ATPNull
import ATJHalf
noncomputable section
namespace Pairing.Work.Growth
open Finset Board
set_option maxHeartbeats 3000000
variable {n p q i j : ℕ} {a : ℝ}

/-- For primes q ≥ 1582 the twenty triangles by themselves beat the
full independent baseline all the way from 0.495 to 0.5. -/
theorem atFiveWin (hq : q.Prime) (big : 1582 ≤ q) (lo : 99/200 ≤ a) (hi : a ≤ 1/2) :
    0 < atGap q a := by
  exact sub_pos.mpr ((atpNull (by decide : Nat.Prime 3) hq (by decide) (by omega)
    (by omega) lo hi).trans_le (atFiveBound (by linarith) hi))

theorem atFiveLose (big : 1582 ≤ q) (ap : 0 < a) (hi : a ≤ 1/4) :
    atGap q a < 0 := by
  apply sub_neg.mpr
  rw [← Nat.mul_assoc]
  exact atFiveShort q big ap hi

/-- At least two distinct ties for the restricted numerator against the
full independent baseline. The second precedes the actual graph's tail tie. -/
theorem atTwoTies (hq : q.Prime) (big : 1582 ≤ q) :
    ∃ v : ℝ, ZShape (2*(3*q)) (1/2) v ∧
      (∃ u ∈ Set.Ioo (1/4:ℝ) (99/200), atGap q u = 0) ∧
      (∃ w ∈ Set.Ioo (1/2:ℝ) v, atGap q w = 0) := by
  obtain ⟨v,h⟩ := atjHalfPair (by decide : Nat.Prime 3) hq (by decide) (by omega) big
  refine ⟨v,h,?_,?_⟩
  · exact intermediate_value_Ioo (by norm_num : (1/4:ℝ) ≤ 99/200)
      (atContinuous q).continuousOn
      ⟨atFiveLose big (by norm_num) le_rfl,atFiveWin hq big le_rfl (by norm_num)⟩
  · exact intermediate_value_Ioo' h.1.le (atContinuous q).continuousOn
      ⟨atGapAtTie (by omega) h.2.1,atFiveWin hq big (by norm_num) le_rfl⟩

#print axioms atFiveWin
#print axioms atFiveLose
#print axioms atTwoTies
end Pairing.Work.Growth
