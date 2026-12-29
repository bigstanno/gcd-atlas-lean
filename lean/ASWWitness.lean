import ASWPair
import ASWMass
import ARWitness
noncomputable section
namespace Pairing.Work.Growth
open Finset
set_option maxHeartbeats 2500000
attribute [local irreducible] afPart ahV anScale anX anZ

theorem aswWitness : afPart (3505934-1) (3/8) 2655 < 0 := by
  rw [anSign (n:=3505934) (by decide) (by decide) (by norm_num),
      show (3505934-1:ℕ)/2655=1320 by decide, show Nat.gcd 2655 3505934=1 by decide, anGain]
  apply sub_neg.mpr
  have nn : 0 ≤ anZ 3505934 1320 1 (3/8) :=
    by rw [anZ]; exact ahQNonneg (anLinePos 3505934 1 (3/8))
  refine lt_of_le_of_lt (mul_le_mul aswScaleBound aswZBound nn (by norm_num)) ?_
  refine lt_of_lt_of_le ?_ (mul_le_mul aswVBound aswXBound (by norm_num) (ahVPos (by decide) _))
  norm_num

theorem aswAttained1320 : arAttained 1320 :=
  ⟨1321,1327,2655,by decide +kernel,by decide +kernel,by decide,by decide,by decide,
    3/8,by norm_num,le_rfl,aswWitness.le,by decide⟩

#print axioms aswWitness
#print axioms aswAttained1320
end Pairing.Work.Growth
