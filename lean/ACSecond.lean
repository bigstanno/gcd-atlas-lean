import ACInterior
noncomputable section
namespace Pairing.Work.Growth
open Finset ArithmeticFunction
open scoped ArithmeticFunction
set_option maxHeartbeats 2200000
set_option maxRecDepth 12000
variable {m : ℕ}

def acFirstTwo (m a b : ℕ) : Prop :=
  a ∈ acXs m ∧ b ∈ acXs m ∧ a < b ∧ (∀ d ∈ acXs m, d = a ∨ b ≤ d) ∧
    ∃ d ∈ acXs m, b < d

instance (m a b : ℕ) : Decidable (acFirstTwo m a b) := by unfold acFirstTwo; infer_instance

theorem acSecond10 : acFirstTwo 9 100 225 := by decide +kernel
theorem acSecond14 : acFirstTwo 13 196 441 := by decide +kernel
theorem acSecond22 : acFirstTwo 21 484 1089 := by decide +kernel
theorem acSecond26 : acFirstTwo 25 676 1521 := by decide +kernel

theorem acSecondFails {a b : ℕ} (h : acFirstTwo m a b) (hm : 2 ≤ m)
    (neg : aaG m (Real.log b) < 0) : ¬ acProductTest m := by
  intro test
  have lo := test b h.2.1 ⟨a,h.1,h.2.2.1⟩ h.2.2.2.2
  exact lo.not_gt ((acNeg hm (acXsPos h.2.1)).mp neg)

#print axioms acSecond10
#print axioms acSecond14
#print axioms acSecond22
#print axioms acSecond26
#print axioms acSecondFails
end Pairing.Work.Growth
