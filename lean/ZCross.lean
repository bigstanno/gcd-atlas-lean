import ZGood
import ZSingle
import ZFloor
import ZCap
noncomputable section
namespace Pairing.Work.Growth
open Board Finset Equiv Filter
open scoped Topology
set_option maxHeartbeats 3200000
set_option maxRecDepth 18000

variable {n : ℕ}
attribute [local irreducible] zObs zNull nScore

/-- At any exponent at least one where the original permutation ratio
falls to or below one, every later score is strictly smaller. -/
theorem zNoReturn (hn : 145 ≤ n) (h : Study03.Good n)
    {a b : ℝ} (a1 : 1 ≤ a) (ab : a < b) (low : nScore a n ≤ 1) :
    nScore b n < nScore a n := by
  have hp : 0 < Study03.ell n := Nat.minFac_pos _
  have pos : 0 < Study03.unit3 (Study03.ell n) := by unfold Study03.unit3; positivity
  have four : 4 ≤ n := by omega
  exact zAfter four pos (zAntitone pos (zCap four)) (zGood hn h)
    (fun x hx => zFloor hn _ (zero_le_one.trans hx)) a1 ab low

/-- Fully analytic form. No finite classification table is required. -/
theorem zLargeNoReturn (hn : 1000000 ≤ n) (nr : ¬Study03.twicePrime n)
    {a b : ℝ} (a1 : 1 ≤ a) (ab : a < b) (low : nScore a n ≤ 1) :
    nScore b n < nScore a n := by
  have ng : ¬Study03.rev n := by
    rintro ⟨_,d,pr⟩
    exact nr ⟨n/2,pr,by omega,by omega⟩
  exact zNoReturn (by omega) (Study03.tailGood hn ng) a1 ab low

theorem zLargeUnique (hn : 1000000 ≤ n) (nr : ¬Study03.twicePrime n)
    {a b : ℝ} (a1 : 1 ≤ a) (b1 : 1 ≤ b) (ha : nScore a n = 1)
    (hb : nScore b n = 1) : a = b := by
  rcases lt_trichotomy a b with lt|eq|gt
  · exact False.elim ((zLargeNoReturn hn nr a1 lt ha.le).ne (hb.trans ha.symm))
  · exact eq
  · exact False.elim ((zLargeNoReturn hn nr b1 gt hb.le).ne (ha.trans hb.symm))

#print axioms zNoReturn
#print axioms zLargeNoReturn
#print axioms zLargeUnique
end Pairing.Work.Growth
