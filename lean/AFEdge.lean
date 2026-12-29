import AFJordan
import AEScore

noncomputable section
namespace Pairing.Work.Growth
open Finset
variable {m : ℕ}

/-- The denominator of the kernel, inverted on pairs of multiples of d. -/
def afMask (a : ℝ) (d : ℕ) (k : Fin m × Fin m) : ℝ :=
  if d ∣ k.1.val+1 ∧ d ∣ k.2.val+1 then
    ((Arrival.size k.1 * Arrival.size k.2) ^ a)⁻¹ else 0

private theorem afCommon (k : Fin m × Fin m) :
    (Nat.gcd (k.1.val+1) (k.2.val+1)).divisors =
      (Icc 1 m).filter (fun d => d ∣ k.1.val+1 ∧ d ∣ k.2.val+1) := by
  have gp := Nat.gcd_pos_of_pos_left (k.2.val+1) (Nat.succ_pos k.1.val)
  ext d
  rw [Nat.mem_divisors, Nat.dvd_gcd_iff, mem_filter, mem_Icc]
  constructor
  · rintro ⟨⟨h₁,h₂⟩,_⟩
    have dp := Nat.pos_of_dvd_of_pos h₁ (Nat.succ_pos k.1.val)
    have dm := Nat.le_of_dvd (Nat.succ_pos k.1.val) h₁
    exact ⟨⟨dp, le_trans dm k.1.isLt⟩, h₁, h₂⟩
  · exact fun h => ⟨h.2, gp.ne'⟩

/-- The exact common-divisor decomposition, valid even on the diagonal. -/
theorem afEdge {a : ℝ} (ha : 0 < a) (k : Fin m × Fin m) :
    aeW a k = ∑ d ∈ Finset.Icc 1 m, afJ a d * afMask a d k := by
  have gp := Nat.gcd_pos_of_pos_left (k.2.val+1) (Nat.succ_pos k.1.val)
  have sp := mul_pos (Arrival.sizePos k.1) (Arrival.sizePos k.2)
  rw [aeW, Halves.power, Study03.kernelValue, Real.div_rpow (by positivity) sp.le,
      ← Real.rpow_natCast_mul (by positivity), Nat.cast_ofNat, ← afJSum ha gp,
      afCommon, div_eq_mul_inv, sum_mul, sum_filter]
  simp only [afMask, mul_ite, mul_zero]

#print axioms afEdge
end Pairing.Work.Growth
