import AHProofRoot
noncomputable section
namespace Pairing.Work.Growth
open Finset
set_option maxHeartbeats 2000000
set_option maxRecDepth 18000

def ahDigit (t i : ℕ) := Nat.mod (Nat.shiftRight t (40*i)) 1099511627776

def ahBox (t i b : ℕ) : Prop :=
  if b = 0 then ahDigit t i = 0 else
  (ahDigit t i)^16*b^15 ≤ 1000000000000^16 ∧ 1000000000000^16 ≤ (ahDigit t i+1)^16*b^15

instance (t i b : ℕ) : Decidable (ahBox t i b) := by unfold ahBox; split <;> infer_instance

def ahIntSum (f : ℕ → ℕ) := ((List.range 101).map f).sum

def ahOK (t : ℕ) (b : ℕ → ℕ) :=
  (List.range 101).all fun i => decide (ahBox t i (b i))

def ahLower (t : ℕ) := ahIntSum (ahDigit t) ^ 2
def ahUpper (t : ℕ) := ahIntSum (fun i => ahDigit t i+1) ^ 2
def ahLowerSq (t : ℕ) := ahIntSum (fun i => (ahDigit t i)^2)
def ahUpperSq (t : ℕ) := ahIntSum (fun i => (ahDigit t i+1)^2)

def ahValue (b : ℕ → ℕ) (i : ℕ) := ((b i:ℝ)⁻¹) ^ (15/16:ℝ)
def ahRaw (b : ℕ → ℕ) :=
  (∑ i ∈ range 101, ahValue b i)^2 - ∑ i ∈ range 101, (ahValue b i)^2
def ahBoxDen (d : ℕ) (v : Bool) (i : ℕ) :=
  if d ∣ i+1 then (if v then (i+1)*aaDen i 101 else i+1) else 0

private theorem ahCast (f : ℕ → ℕ) :
    (ahIntSum f:ℝ) = ∑ i ∈ range 101, (f i:ℝ) := by
  have h (n : ℕ) : (((List.range n).map f).sum:ℝ) = ∑ i ∈ range n, (f i:ℝ) := by
    induction n with
    | zero => simp
    | succ n ih => simp [List.range_succ,sum_range_succ,ih]
  exact h 101

private theorem ahBounds (t : ℕ) (b : ℕ → ℕ) (h : ahOK t b = true) :
    (ahLower t:ℝ) - ahUpperSq t ≤ 1000000000000000000000000 * ahRaw b ∧
      1000000000000000000000000 * ahRaw b ≤ (ahUpper t:ℝ) - ahLowerSq t := by
  have hh (i : ℕ) (hi : i ∈ range 101) :
      (ahDigit t i:ℝ) ≤ 1000000000000 * ahValue b i ∧
      1000000000000 * ahValue b i ≤ ((ahDigit t i + 1 : ℕ):ℝ) := by
    have c : ahBox t i (b i) := of_decide_eq_true
      (List.all_eq_true.mp h i (List.mem_range.mpr (mem_range.mp hi)))
    unfold ahBox at c
    split at c
    next zero => norm_num [ahValue,c,zero,Real.zero_rpow]
    next nz =>
      rw [Nat.cast_add,Nat.cast_one]
      exact ahRoot (Nat.pos_of_ne_zero nz) c.1 c.2
  have hp (i : ℕ) : 0 ≤ 1000000000000 * ahValue b i := by unfold ahValue; positivity
  have l := sum_le_sum fun i hi => (hh i hi).1
  have u := sum_le_sum fun i hi => (hh i hi).2
  have l2 := sum_le_sum fun i hi => pow_le_pow_left₀ (by positivity) (hh i hi).1 2
  have u2 := sum_le_sum fun i hi => pow_le_pow_left₀ (hp i) (hh i hi).2 2
  have pl := pow_le_pow_left₀ (by positivity) l 2
  have pu := pow_le_pow_left₀ (sum_nonneg fun i _ => hp i) u 2
  simp only [mul_pow,← mul_sum] at l2 u2 pl pu
  simp only [ahLower,ahUpper,ahLowerSq,ahUpperSq,ahRaw,Nat.cast_pow,ahCast]
  constructor <;> linarith only [pl,pu,l2,u2]

theorem ahLo (t : ℕ) (b : ℕ → ℕ) (k : ℕ) (h : ahOK t b = true)
    (l : k*1000000000000 + ahUpperSq t ≤ ahLower t) : (k:ℝ)/1000000000000 ≤ ahRaw b := by
  have r : (k:ℝ)*1000000000000 + ahUpperSq t ≤ ahLower t := by exact_mod_cast l
  linarith only [r,(ahBounds t b h).1]

theorem ahHi (t : ℕ) (b : ℕ → ℕ) (k : ℕ) (h : ahOK t b = true)
    (l : ahUpper t ≤ k*1000000000000 + ahLowerSq t) : ahRaw b ≤ (k:ℝ)/1000000000000 := by
  have r : (ahUpper t:ℝ) ≤ (k:ℝ)*1000000000000 + ahLowerSq t := by exact_mod_cast l
  linarith only [r,(ahBounds t b h).2]

end Pairing.Work.Growth
