import AIMain
noncomputable section
namespace Pairing.Work.Growth
open Finset

/-- The mean shuffled triangle sum for the old directed edges. -/
def ajNull (n : ℕ) (a : ℝ) : ℝ :=
  let s := acPairs (n-1)
  (∑ k ∈ s, aeW a k) * aeAvg s (aeV a)

end Pairing.Work.Growth
