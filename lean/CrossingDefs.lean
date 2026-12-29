import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Order.Monotone.Basic
import Mathlib.NumberTheory.LSeries.RiemannZeta

noncomputable section

namespace PrimeAtlas.Spec

open Finset

/-- Raw pairwise GCD edge weight raised to real exponent `a`,
for 0-indexed labels representing positive integers `i + 1` and `j + 1`. -/
def rawKernel (a : ℝ) (i j : ℕ) : ℝ :=
  ((Nat.gcd (i + 1) (j + 1) : ℝ) ^ 2 /
    (((i + 1 : ℕ) : ℝ) * ((j + 1 : ℕ) : ℝ))) ^ a

/-- Sum over all ordered distinct pairs `(i, j)` in `Fin m × Fin m`. -/
def rawOffSum {m : ℕ} (f : Fin m → Fin m → ℝ) : ℝ :=
  ∑ i : Fin m, ∑ j : Fin m, if i = j then 0 else f i j

/-- Self-contained mathematical definition of the fixed-arrival observed triangle sum
`S_n(a) = ∑_{1 ≤ i ≠ j < n} (W_{ij} W_{in} W_{jn})^a`. -/
def rawObs (a : ℝ) (n : ℕ) : ℝ :=
  let m := n - 1
  rawOffSum (fun i j : Fin m => rawKernel a i j * (rawKernel a i m * rawKernel a j m))

/-- Self-contained mathematical definition of the fixed-arrival triangle score `A_a(n)`
expressed directly in terms of `Nat.gcd`, `Finset.sum`, and `Real.rpow`,
with zero dependence on any Prime Atlas helper definition. -/
def rawScore (a : ℝ) (n : ℕ) : ℝ :=
  let m := n - 1
  let w := fun i j : Fin m => rawKernel a i j
  let v := fun i : Fin m => rawKernel a i m
  (rawOffSum (fun i j => w i j * (v i * v j)) /
    rawOffSum (fun i j => v i * v j)) /
  (rawOffSum w / ((m : ℝ) * ((m : ℝ) - 1)))

/-- Explicit exponent threshold `B(p, ε)` for the sharp two-term crossing law (`AVSSharp`). -/
def rawSharpB (p : ℕ) (ε : ℝ) : ℝ :=
  max 8 (Real.log (max (576 * (p : ℝ) ^ 2) ((3 / 2) / (ε * Real.log p))) / Real.log (3 / 2))

/-- Explicit prime threshold `Q(p, ε)` for the sharp two-term crossing law (`AVSSharp`). -/
def rawSharpQ (p : ℕ) (ε : ℝ) : ℕ :=
  max (3 * p) (max (4999999 / (2 * p) + 1)
    (⌊(p : ℝ) ^ (rawSharpB p ε) / (7 * p)⌋₊ + 1))

/-- Local Euler factor `E_ℓ` for the `a = 1/3` ordinary-mass limit. -/
def rawEulerE (ℓ : ℕ) : ℝ :=
  let a0 := (((ℓ : ℝ) - 1 + (ℓ : ℝ) ^ (2 / 3 : ℝ)) / ℓ)
  (a0 ^ 2 * (1 - 1 / (ℓ : ℝ) ^ (4 / 3 : ℝ)) + (1 - 1 / (ℓ : ℝ) ^ (2 / 3 : ℝ))) /
    (1 - 1 / (ℓ : ℝ) ^ 2)

/-- Exact closed-form ordinary-mass limit `L_3 = 9 · ζ(4/3)/ζ(2) · E_2 · E_3` at `a = 1/3`. -/
def rawLimitL3 : ℝ :=
  9 * ((riemannZeta ((4 / 3 : ℝ) : ℂ)).re / (riemannZeta 2).re) * rawEulerE 2 * rawEulerE 3

end PrimeAtlas.Spec
