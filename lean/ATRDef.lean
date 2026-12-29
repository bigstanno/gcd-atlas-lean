import ASMain
noncomputable section
namespace Pairing.Work.Growth

/-- Incoming weights at the lower endpoint after cancelling q. -/
def atrF (n i : ℕ) : ℝ := ((Nat.gcd (i+1) n : ℝ) / ((i:ℝ)+1))^(3/4:ℝ)

/-- The same weights restricted to even labels, indexed from zero. -/
def atrE (n i : ℕ) : ℝ := if 2 ∣ i+1 then atrF n i else 0

end Pairing.Work.Growth
