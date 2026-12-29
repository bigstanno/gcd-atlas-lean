import AACov
import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt

noncomputable section
namespace Pairing.Work.Growth
open Finset

def abLog (i : ℕ) : ℝ := Real.log (i+1 : ℕ)
def abSum (m : ℕ) : ℝ := ∑ i ∈ range m, abLog i
def abSq (m : ℕ) : ℝ := ∑ i ∈ range m, (abLog i)^2
def abHit (d i : ℕ) : ℝ := if d ∣ i+1 then 1 else 0
def abG (i j : ℕ) : ℝ := Real.log (Nat.gcd (i+1) (j+1))
def abGRow (m i : ℕ) : ℝ := ∑ j ∈ range m, abG i j
def abIn (m i : ℕ) : ℝ := abG i m
def abCross (m : ℕ) (f g : ℕ → ℝ) : ℝ :=
  (m:ℝ) * (∑ i ∈ range m, f i * g i) -
    (∑ i ∈ range m, f i) * (∑ i ∈ range m, g i)
def abC (m : ℕ) : ℝ := aaCov m / ((m:ℝ) * ((m:ℝ)-1))
end Pairing.Work.Growth
