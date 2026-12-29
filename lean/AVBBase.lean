import AFJordan

noncomputable section
namespace Pairing.Work.Growth
open Finset

/-- Mean of gcd(dx,6)^(2/3) over one period, via common multiples. -/
def avbA (d : ℕ) : ℝ :=
  ∑ h ∈ (6:ℕ).divisors, afJ (1/3) h * ((d:ℝ) / Nat.lcm d h)

/-- Series for the mass of the ordered ordinary pairs at one third. -/
def avbLimit : ℝ := ∑' d : ℕ, afJ (1/3) d * (3 * avbA d / d)^2

end Pairing.Work.Growth
