import AWMain
import AVCoverage
noncomputable section
namespace Pairing.Work.Growth
open Finset Board Filter
open scoped Topology
set_option maxHeartbeats 3000000
variable {m n p q : ℕ} {a : ℝ}

attribute [local irreducible] nScore asfPrimes

/-- Exact reduction. The earlier finite certificates are used only in this corollary. -/
theorem awGlobalIff :
    (∀ p q : ℕ, p.Prime → q.Prime → 3 ≤ p → p ≤ q →
      ∃! a : ℝ, 0 < a ∧ nScore a (2*(p*q)) = 1) ↔
    (aucLong 182 ∧ avRemaining ∧ ∀ p ∈ asfPrimes 1582, p ≠ 3 → awRemaining p) := by
  rw [avGlobalIff]
  refine and_congr_right fun _ => and_congr_right fun _ => ?_
  apply forall_congr'
  intro p
  apply forall_congr'
  intro h
  obtain ⟨_,pg,hp⟩ := asfMem.mp h
  exact imp_congr_right fun _ => awFixedIff hp pg

#print axioms awGlobalIff
end Pairing.Work.Growth
