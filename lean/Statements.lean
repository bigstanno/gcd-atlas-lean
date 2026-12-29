import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Topology.Algebra.InfiniteSum.Real

noncomputable section
namespace PrimeAtlas

def z (r : ℝ) := ∑' n : ℕ, ((n:ℝ)+1)^(-r)

def A (s : ℝ) :=
  2 * (∑' n : ℕ, (∑ i ∈ Finset.range n, ((i:ℝ)+1)^(-s)) *
    ((n:ℝ)+1)^(-s-1)) / z (2*s+1)

def C (s : ℝ) :=
  let v := z (2*s)
  let u := (2:ℝ)^(-2*s)
  v^3 / z (4*s) * (1/u + (1-u)*(3-u)/(1+u)) + v*(3-u-1/u)

def Y (s : ℝ) := A s * ((2:ℝ)^s + (2:ℝ)^(-s))/(1-s)

/-- One crossing in the specified open bracket, unique in the entire open strip. -/
def LimitingCrossing : Prop :=
  ∃ s ∈ Set.Ioo (27737560827/34359738368 : ℝ) (27737560833/34359738368),
    C s / Y s = 1 ∧ ∀ t ∈ Set.Ioo (1/2 : ℝ) 1, C t / Y t = 1 → t = s

end PrimeAtlas
